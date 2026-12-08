// SPDX-License-Identifier: MIT
#include "s2_hbl_h264.h"
#include <kaihen.h>
#include <malloc.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../../stream-module/source/poc_tipc.h"

#define S2_RELAY_CMD_POLL_VIEWER  1u
#define S2_RELAY_CMD_SUBMIT_H264  2u
#define S2_RELAY_CMD_ACQUIRE_TMEM 5u
#define S2_RELAY_CMD_WAIT_SLOT    6u
#define S2_RELAY_CMD_RELEASE_TMEM  7u
#define S2_RELAY_CMD_GET_CONFIG    8u
#define S2_RELAY_CMD_SET_USB_PAUSE 11u
#define S2_WAIT_SLOT_FLAG_LIVE_CFG 0x80000000u
#define S2_NV12_STRIDE_CFG_DIRTY   0x80000000u

static inline u32 hbl_calc_vbv_bits(u32 bitrate_bps) {
    u32 vbv = bitrate_bps / 6u;
    if (vbv < 333333u)  vbv = 333333u;
    if (vbv > 8000000u) vbv = 8000000u;
    return vbv;
}

static u32 hbl_set_dynamic_bitrate_7f(void* tls, Handle enc_svc, u32 bitrate_bps, bool force_idr) {
    if (enc_svc == INVALID_HANDLE || bitrate_bps == 0u) return 1u;
    PocEncoderDynamicConfig dyn;
    memset(&dyn, 0, sizeof(dyn));
    /* Verified via 0081:0xbf630 + 0081:0xb56e0:
     * - dyn.bitrate (+0x18, param_2[6]): target bitrate in bps
     * - dyn.force_idr (+0x1c, param_2[7] bit0): Force IDR on user change (+0x1d..+0x1f == 0)
     * - dyn.max_frame_bytes (+0x24, param_2[9]): VirtualBufferSize in bits (clamped [333333..8000000]) */
    dyn.bitrate         = bitrate_bps;
    dyn.force_idr       = force_idr ? 1u : 0u;
    dyn.max_frame_bytes = hbl_calc_vbv_bits(bitrate_bps);
    poc_pack_enc_dynamic_cfg(tls, &dyn);
    Result drc = svcSendSyncRequest(enc_svc);
    if (R_FAILED(drc)) return (u32)drc;
    return poc_parse_result(tls);
}
#define S2_ENC_RESULT_BUSY          0x001CEE6Fu
#define S2_ENC_RESULT_EAGAIN        0x001CF06Fu
#define S2_ENC_RESULT_OUT_TOO_SMALL 0x000FA86Fu      /* VIDENC_RESULT_OUTPUT_TOO_SMALL = MAKERESULT(111, 2004) */
#define S2_ENC_REUSE_WAIT_NS        50000000ULL      /* 50 ms bounded wait for per-slot GsvNativeSync reuse fence */
#define S2_ENC_REUSE_POLL_NS        100000ULL        /* 100 us poll interval (matches libounce NATIVE_SYNC_POLL_NS) */
#define S2_HBL_MAX_SLOTS            8u
#define S2_HBL_CAP_W              1920u
#define S2_HBL_CAP_H              1080u
#define S2_HBL_BITRATE            14000000u
#define S2_HBL_CSD_HEADROOM       0x1000u            /* 4 KiB CSD prepend headroom before 0x7e out_buf */
#define S2_HBL_OUT_STAGE_CAP      0x17C000u          /* > 1080p req_out_size (0x17BB00) */
#define S2_HBL_RELAY_MAX          0x17C000u          /* max packet size relayed to OunceDVR */

typedef struct {
    u16 flags;
    u16 width;
    u16 height;
    u16 reserved;
} S2RelayH264In;

typedef struct {
    u32 seq;
    u32 bytes;
    u16 width;
    u16 height;
    u32 stride;
} S2PullNv12Reply;

_Static_assert(sizeof(S2PullNv12Reply) == 16, "S2PullNv12Reply must be 16 bytes");

typedef struct {
    u32 work_size;
    u32 pool_size;
    u32 slot_stride;
    u32 num_slots;
} S2RelayTmemOut;

_Static_assert(sizeof(S2RelayTmemOut) == 16, "S2RelayTmemOut must be 16 bytes");

typedef struct {
    u32 last_seq;
    u32 target_slot;
} S2RelayWaitSlotIn;

_Static_assert(sizeof(S2RelayWaitSlotIn) == 8, "S2RelayWaitSlotIn must be 8 bytes");

static u8 g_hbl_out_stage[0x17D000] __attribute__((aligned(0x1000)));
_Static_assert(S2_HBL_CSD_HEADROOM + S2_HBL_OUT_STAGE_CAP == sizeof(g_hbl_out_stage),
               "g_hbl_out_stage must equal CSD headroom + out cap");

static atomic_bool g_hbl_running = false;
static Thread      g_hbl_thr;
static bool        g_hbl_thr_started = false;
static Handle      g_sm_proxy_h = INVALID_HANDLE;
static Handle      g_fs_root_h  = INVALID_HANDLE;
static Service     g_relay_srv = {0};
static Mutex       g_usb_ctrl_lock;
static Service     g_usb_ctrl_srv = {0};

static Mutex                  g_nro_lock;
static bool                   g_nro_active = false;
static const volatile Handle* g_nro_gsv_srv_ptr = NULL;
static const volatile Handle* g_nro_gsv_sync_ptr = NULL;
static const char*            g_nro_source_tag = "GSVT_11";
static u64                    g_nro_load_tick = 0;
static atomic_bool            g_session_abort = false;
static atomic_bool            g_session_in_progress = false;
static atomic_uint            g_nro_gen = 0u;

static void hbl_write_log(const char* stage, const char* src, Result rc, u32 ipc_res) {
    if (g_fs_root_h == INVALID_HANDLE) return;
    u64 sysres = 0, mem_tot = 0, mem_used = 0;
    svcGetInfo(&sysres,   InfoType_SystemResourceSizeTotal, CUR_PROCESS_HANDLE, 0);
    svcGetInfo(&mem_tot,  InfoType_TotalMemorySize,         CUR_PROCESS_HANDLE, 0);
    svcGetInfo(&mem_used, InfoType_UsedMemorySize,          CUR_PROCESS_HANDLE, 0);

    char msg[256];
    int n = snprintf(msg, sizeof(msg),
        "[s2-hbl-h264] stage=%s src=%s rc=0x%X ipc=0x%X sysres=0x%lX mem=%lu/%lu MiB\n",
        stage, src ? src : "NONE", (u32)rc, ipc_res, (unsigned long)sysres,
        (unsigned long)(mem_used >> 20), (unsigned long)(mem_tot >> 20));
    if (n <= 0) return;
    size_t len = (size_t)n;
    if (len >= sizeof(msg)) len = sizeof(msg) - 1;

    Service fs_srv;
    serviceCreate(&fs_srv, g_fs_root_h);
    fs_srv.own_handle = 0;
    Handle sd_h = INVALID_HANDLE;
    if (R_FAILED(serviceDispatch(&fs_srv, 18 /* OpenSdCardFileSystem */,
            .out_handle_attrs = { SfOutHandleAttr_HipcMove },
            .out_handles = &sd_h)) || sd_h == INVALID_HANDLE) return;

    FsFileSystem sd = {0};
    serviceCreate(&sd.s, sd_h);
    char path[FS_MAX_PATH];
    memset(path, 0, sizeof(path));
    memcpy(path, "/OunceDVR", 9);
    (void)fsFsCreateDirectory(&sd, path);
    memcpy(path, "/OunceDVR/logs", 14);
    (void)fsFsCreateDirectory(&sd, path);
    memcpy(path, "/OunceDVR/logs/hb-h264.log", 26);
    (void)fsFsCreateFile(&sd, path, 0, 0);
    FsFile f = {0};
    if (R_SUCCEEDED(fsFsOpenFile(&sd, path, FsOpenMode_Write | FsOpenMode_Append, &f))) {
        s64 cur_sz = 0;
        if (R_FAILED(fsFileGetSize(&f, &cur_sz)) || cur_sz < 0) cur_sz = 0;
        if (cur_sz > (256 * 1024)) {
            if (R_SUCCEEDED(fsFileSetSize(&f, 0))) cur_sz = 0;
        }
        fsFileWrite(&f, cur_sz, msg, len, FsWriteOption_Flush);
        fsFileClose(&f);
    }
    fsFsClose(&sd);
}

static u8          g_csd_buf[512];
static size_t      g_csd_len = 0;

static void close_tipc(Handle* h) {
    if (!h || *h == INVALID_HANDLE) return;
    u64* tls64 = (u64*)armGetTls();
    tls64[0] = 0x0fULL;
    svcSendSyncRequest(*h);
    svcCloseHandle(*h);
    *h = INVALID_HANDLE;
}

static void close_raw(Handle* h) {
    if (!h || *h == INVALID_HANDLE) return;
    svcCloseHandle(*h);
    *h = INVALID_HANDLE;
}

static Result sm_proxy_get_service(const char* name, Handle* out_h) {
    *out_h = INVALID_HANDLE;
    if (g_sm_proxy_h == INVALID_HANDLE) return MAKERESULT(Module_Libnx, LibnxError_NotInitialized);
    Service sm_s;
    serviceCreate(&sm_s, g_sm_proxy_h);
    sm_s.own_handle = 0;
    SmServiceName sname = smEncodeName(name);
    return serviceDispatchIn(&sm_s, 1 /* GetServiceHandle */, sname,
        .out_handle_attrs = { SfOutHandleAttr_HipcMove },
        .out_handles = out_h,
    );
}

static Result relay_open_plugin(Service* out) {
    Service hen = {0};
    Result rc = kaihenOpenHomebrewSession(ldrRoGetServiceSession(), &hen);
    if (R_FAILED(rc)) return rc;
    HenPluginName pname;
    memset(&pname, 0, sizeof(pname));
    memcpy(pname.name, "OunceDVR", 8);
    rc = henOpenPlugin(&hen, &pname, out);
    serviceClose(&hen);
    return rc;
}

static Result relay_poll_viewer(u32* out_active) {
    *out_active = 0u;
    if (!serviceIsActive(&g_relay_srv)) return MAKERESULT(Module_Libnx, LibnxError_NotInitialized);
    return serviceDispatchOut(&g_relay_srv, S2_RELAY_CMD_POLL_VIEWER, *out_active);
}

static Result relay_acquire_tmem(S2RelayTmemOut* out_info, Handle* out_work, Handle* out_pool1) {
    memset(out_info, 0, sizeof(*out_info));
    *out_work  = INVALID_HANDLE;
    *out_pool1 = INVALID_HANDLE;
    if (!serviceIsActive(&g_relay_srv))
        return MAKERESULT(Module_Libnx, LibnxError_NotInitialized);
    Handle handles[2] = { INVALID_HANDLE, INVALID_HANDLE };
    Result rc = serviceDispatchOut(&g_relay_srv, S2_RELAY_CMD_ACQUIRE_TMEM, *out_info,
        .out_handle_attrs = { SfOutHandleAttr_HipcCopy, SfOutHandleAttr_HipcCopy },
        .out_handles = handles,
    );
    if (R_SUCCEEDED(rc)) {
        *out_work  = handles[0];
        *out_pool1 = handles[1];
    } else {
        close_raw(&handles[0]);
        close_raw(&handles[1]);
    }
    return rc;
}

static Result relay_wait_slot(u32 last_seq, u32 target_slot, S2PullNv12Reply* out_reply) {
    memset(out_reply, 0, sizeof(*out_reply));
    if (!serviceIsActive(&g_relay_srv))
        return MAKERESULT(Module_Libnx, LibnxError_NotInitialized);
    S2RelayWaitSlotIn in = { last_seq, target_slot };
    return serviceDispatchInOut(&g_relay_srv, S2_RELAY_CMD_WAIT_SLOT, in, *out_reply);
}

static Result relay_release_tmem(void) {
    if (!serviceIsActive(&g_relay_srv))
        return MAKERESULT(Module_Libnx, LibnxError_NotInitialized);
    return serviceDispatch(&g_relay_srv, S2_RELAY_CMD_RELEASE_TMEM);
}

typedef struct {
    u32 bitrate_bps;
    u32 cfg_gen;
} S2RelayConfigOut;

static Result relay_get_config(S2RelayConfigOut* out_cfg) {
    memset(out_cfg, 0, sizeof(*out_cfg));
    if (!serviceIsActive(&g_relay_srv))
        return MAKERESULT(Module_Libnx, LibnxError_NotInitialized);
    return serviceDispatchOut(&g_relay_srv, S2_RELAY_CMD_GET_CONFIG, *out_cfg);
}

static Result relay_submit_h264(u16 flags, u16 w, u16 h, const void* data, size_t size) {
    if (!serviceIsActive(&g_relay_srv) || !data || size == 0)
        return MAKERESULT(Module_Libnx, LibnxError_BadInput);
    S2RelayH264In in_hdr = { flags, w, h, 0u };
    return serviceDispatchIn(&g_relay_srv, S2_RELAY_CMD_SUBMIT_H264, in_hdr,
        .buffer_attrs = { SfBufferAttr_HipcMapAlias | SfBufferAttr_In },
        .buffers = { { data, size } },
    );
}

static bool drain_and_relay_h264(void* tls, Handle enc_svc, u8* out_buf, size_t* enc_out_cap_io,
                                 const char* handle_src, bool* out_too_small_logged,
                                 u64* last_active_tick_io, u64 suspend_gap_ticks, bool* out_suspended,
                                 bool* out_fatal, const char** out_stage, Result* out_rc, u32* out_ipc) {
    *out_fatal = false;
    bool drained_any = false;
    for (int p = 0; p < 8; p++) {
        if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) {
            *out_fatal = true;
            if (out_stage) *out_stage = "DRAIN_ABORT";
            break;
        }
        u64 t_before_7e = armGetSystemTick();
        if (last_active_tick_io && suspend_gap_ticks != 0ULL &&
            (t_before_7e < *last_active_tick_io || (t_before_7e - *last_active_tick_io) >= suspend_gap_ticks)) {
            if (out_suspended) *out_suspended = true;
            break;
        }
        size_t cur_cap = *enc_out_cap_io;
        PocEncoderOutputMeta ometa = {0};
        poc_pack_enc_read_output(tls, out_buf, cur_cap);
        Result grc = svcSendSyncRequest(enc_svc);
        if (R_FAILED(grc)) {
            *out_fatal = true;
            if (out_stage) *out_stage = "DRAIN_SVC";
            if (out_rc) *out_rc = grc;
            break;
        }
        u32 gres = poc_parse_enc_read_output(tls, &ometa);
        if (gres == S2_ENC_RESULT_EAGAIN)
            break;
        if (gres == S2_ENC_RESULT_OUT_TOO_SMALL) {
            /* 0081:0xbf080 re-queues the oversized packet at the queue head when buffer < packet size.
             * Retry once at max staging cap if currently clamped; at max cap it is permanently stuck, so recycle. */
            if (cur_cap < S2_HBL_OUT_STAGE_CAP) {
                *enc_out_cap_io = S2_HBL_OUT_STAGE_CAP;
                continue;
            }
            if (out_too_small_logged && !*out_too_small_logged) {
                *out_too_small_logged = true;
                hbl_write_log("DRAIN_TOO_SMALL", handle_src, 0, gres);
            }
            *out_fatal = true;
            if (out_stage) *out_stage = "DRAIN_TOO_SMALL";
            if (out_ipc) *out_ipc = gres;
            break;
        }
        if (gres != 0u) {
            *out_fatal = true;
            if (out_stage) *out_stage = "DRAIN_IPC";
            if (out_ipc) *out_ipc = gres;
            break;
        }
        if (ometa.actual_bytes == 0u || ometa.actual_bytes > cur_cap)
            break;
        drained_any = true;
        if (ometa.actual_bytes > S2_HBL_RELAY_MAX) {
            if (ometa.remaining_count == 0ULL)
                break;
            continue;
        }

        u64 t_after_7e = armGetSystemTick();
        if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) {
            *out_fatal = true;
            if (out_stage) *out_stage = "DRAIN_ABORT";
            break;
        }
        if (last_active_tick_io && suspend_gap_ticks != 0ULL &&
            (t_after_7e < *last_active_tick_io || (t_after_7e - *last_active_tick_io) >= suspend_gap_ticks)) {
            if (out_suspended) *out_suspended = true;
            break;
        }

        bool is_idr = (ometa.flags & (1ULL << 2)) != 0;
        bool is_csd = (ometa.flags & (1ULL << 4)) != 0;
        Result rrc = 0;
        if (is_csd) {
            if (ometa.actual_bytes <= sizeof(g_csd_buf)) {
                memcpy(g_csd_buf, out_buf, (size_t)ometa.actual_bytes);
                g_csd_len = (size_t)ometa.actual_bytes;
            }
            rrc = relay_submit_h264(2u, S2_HBL_CAP_W, S2_HBL_CAP_H, out_buf, (size_t)ometa.actual_bytes);
        } else if (is_idr && g_csd_len > 0 && g_csd_len <= S2_HBL_CSD_HEADROOM &&
                   (g_csd_len + (size_t)ometa.actual_bytes) <= S2_HBL_RELAY_MAX) {
            u8* merged = out_buf - g_csd_len;
            memcpy(merged, g_csd_buf, g_csd_len);
            rrc = relay_submit_h264(3u, S2_HBL_CAP_W, S2_HBL_CAP_H, merged, g_csd_len + (size_t)ometa.actual_bytes);
        } else {
            rrc = relay_submit_h264(is_idr ? 1u : 0u, S2_HBL_CAP_W, S2_HBL_CAP_H, out_buf, (size_t)ometa.actual_bytes);
        }
        if (R_FAILED(rrc)) {
            *out_fatal = true;
            if (out_stage) *out_stage = "DRAIN_RELAY";
            if (out_rc) *out_rc = rrc;
            break;
        }
        if (last_active_tick_io) {
            *last_active_tick_io = armGetSystemTick();
        }
        /* 0081:0xbf080 reports exact remaining queued packets at tls+0x14; skip redundant EAGAIN IPC when 0. */
        if (ometa.remaining_count == 0ULL)
            break;
    }
    return drained_any;
}

static bool discard_stale_h264(void* tls, Handle enc_svc, u8* out_buf, size_t* enc_out_cap_io) {
    for (int p = 0; p < 16; p++) {
        if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) return false;
        size_t cur_cap = *enc_out_cap_io;
        PocEncoderOutputMeta ometa = {0};
        poc_pack_enc_read_output(tls, out_buf, cur_cap);
        Result grc = svcSendSyncRequest(enc_svc);
        if (R_FAILED(grc)) return false;
        u32 gres = poc_parse_enc_read_output(tls, &ometa);
        if (gres == S2_ENC_RESULT_EAGAIN) return true;
        if (gres == S2_ENC_RESULT_OUT_TOO_SMALL) {
            if (cur_cap < S2_HBL_OUT_STAGE_CAP) {
                *enc_out_cap_io = S2_HBL_OUT_STAGE_CAP;
                continue;
            }
            return false;
        }
        if (gres != 0u) return false;
        /* Keep cached SPS/PPS CSD fresh even when discarding stale pre-HOME output */
        if ((ometa.flags & (1ULL << 4)) != 0ULL &&
            ometa.actual_bytes > 0u && ometa.actual_bytes <= cur_cap &&
            ometa.actual_bytes <= sizeof(g_csd_buf)) {
            memcpy(g_csd_buf, out_buf, (size_t)ometa.actual_bytes);
            g_csd_len = (size_t)ometa.actual_bytes;
        }
        if (ometa.remaining_count == 0ULL) return true;
    }
    return true;
}

static void read_nro_borrowed_gsv_sync(Handle* out_sync) {
    *out_sync = INVALID_HANDLE;
    mutexLock(&g_nro_lock);
    if (g_nro_active && g_nro_gsv_sync_ptr != NULL) {
        u64 paddr = (u64)(uintptr_t)g_nro_gsv_sync_ptr;
        MemoryInfo mi = {0};
        u32 pi = 0;
        if ((paddr & 3ULL) == 0ULL &&
            R_SUCCEEDED(svcQueryMemory(&mi, &pi, paddr)) &&
            (mi.perm & Perm_R) != 0u &&
            paddr >= mi.addr && paddr + 4ULL <= mi.addr + mi.size) {
            *out_sync = *g_nro_gsv_sync_ptr;
        }
    }
    mutexUnlock(&g_nro_lock);
}

static void read_nro_borrowed_gsv1(Handle* out_gsv1, const char** out_src, bool* out_has_srv_ptr) {
    *out_gsv1 = INVALID_HANDLE;
    if (out_src) *out_src = "GSVT_11";
    if (out_has_srv_ptr) *out_has_srv_ptr = false;
    mutexLock(&g_nro_lock);
    if (g_nro_active && g_nro_gsv_srv_ptr != NULL) {
        u64 paddr = (u64)(uintptr_t)g_nro_gsv_srv_ptr;
        MemoryInfo mi = {0};
        u32 pi = 0;
        if ((paddr & 3ULL) == 0ULL &&
            R_SUCCEEDED(svcQueryMemory(&mi, &pi, paddr)) &&
            (mi.perm & Perm_R) != 0u &&
            paddr >= mi.addr && paddr + 4ULL <= mi.addr + mi.size) {
            if (out_has_srv_ptr) *out_has_srv_ptr = true;
            *out_gsv1 = *g_nro_gsv_srv_ptr;
            if (g_nro_source_tag != NULL && out_src) {
                *out_src = g_nro_source_tag;
            }
        }
    }
    mutexUnlock(&g_nro_lock);
}

static bool is_gsv1_handle_live(bool borrowed, Handle h) {
    if (h == INVALID_HANDLE) return false;
    if (!borrowed) return true;
    Handle cur_gsv1 = INVALID_HANDLE;
    read_nro_borrowed_gsv1(&cur_gsv1, NULL, NULL);
    return cur_gsv1 == h;
}

static Result tipc_call_0(Handle h, u32 cmd) {
    u64* tls64 = (u64*)armGetTls();
    u32* tls32 = (u32*)armGetTls();
    tls64[0] = (u64)cmd;
    Result rc = svcSendSyncRequest(h);
    return R_FAILED(rc) ? rc : (Result)tls32[2];
}

static Result tipc_call_0_move(Handle h, u32 cmd, Handle* out_h) {
    *out_h = INVALID_HANDLE;
    u64* tls64 = (u64*)armGetTls();
    u32* tls32 = (u32*)armGetTls();
    tls64[0] = (u64)cmd;
    Result rc = svcSendSyncRequest(h);
    if (R_FAILED(rc)) return rc;
    if ((tls32[1] >> 31) & 1u) {
        Handle moved = (Handle)tls32[3];
        Result out_rc = (Result)tls32[4];
        if (R_SUCCEEDED(out_rc) && moved != INVALID_HANDLE) *out_h = moved;
        else if (moved != INVALID_HANDLE) svcCloseHandle(moved);
        return out_rc;
    }
    return (Result)tls32[2];
}

static Result tipc_enc_outsize_76(Handle enc, u32* out_req_size) {
    *out_req_size = 0;
    u64* tls64 = (u64*)armGetTls();
    u32* tls32 = (u32*)armGetTls();
    tls64[0] = (u64)0x76;
    Result rc = svcSendSyncRequest(enc);
    if (R_FAILED(rc)) return rc;
    Result out_rc = (Result)tls32[2];
    if (R_SUCCEEDED(out_rc)) {
        *out_req_size = tls32[3];
    }
    return out_rc;
}

static Result gsv1_get_pool_size_453(Handle gsv1, u32 w, u32 h, u32 count, u64* out_sz) {
    *out_sz = 0;
    u64* tls64 = (u64*)armGetTls();
    u32* tls32 = (u32*)armGetTls();
    u8*  tls8  = (u8*)armGetTls();
    memset(tls8, 0, 96);
    tls64[0] = (u64)0x453 | (0x11ULL << 32);
    u32 fmt = 4u; /* NV12 Pitch-Linear */
    u16 wm1 = (u16)(w - 1u), hm1 = (u16)(h - 1u);
    memcpy(tls8 + 12, &fmt,   4);
    memcpy(tls8 + 16, &wm1,   2);
    memcpy(tls8 + 18, &hm1,   2);
    memcpy(tls8 + 72, &count, 4);
    Result rc = svcSendSyncRequest(gsv1);
    if (R_FAILED(rc)) return rc;
    Result out_rc = (Result)tls32[2];
    if (R_SUCCEEDED(out_rc)) memcpy(out_sz, tls8 + 12, 8);
    return out_rc;
}

static Result gsv1_create_pool_403(Handle gsv1, u32 w, u32 h, u32 count, u32 mem_id, u32* out_img_id) {
    *out_img_id = 0;
    u64* tls64 = (u64*)armGetTls();
    u32* tls32 = (u32*)armGetTls();
    u8*  tls8  = (u8*)armGetTls();
    memset(tls8, 0, 96);
    tls64[0] = (u64)0x403 | (0x12ULL << 32);
    u32 fmt = 4u;
    u16 wm1 = (u16)(w - 1u), hm1 = (u16)(h - 1u);
    memcpy(tls8 + 12, &fmt,    4);
    memcpy(tls8 + 16, &wm1,    2);
    memcpy(tls8 + 18, &hm1,    2);
    memcpy(tls8 + 72, &count,  4);
    memcpy(tls8 + 76, &mem_id, 4);
    Result rc = svcSendSyncRequest(gsv1);
    if (R_FAILED(rc)) return rc;
    Result out_rc = (Result)tls32[2];
    if (R_SUCCEEDED(out_rc)) *out_img_id = tls32[3];
    return out_rc;
}

/* --- Safe runtime 0081 UserSession finder for NROs when GSVT_11 returns 0x200F3 --- */

#define HBL_MAX_VERIFY_PROBES 16u

typedef struct {
    Handle tested[HBL_MAX_VERIFY_PROBES];
    u32    tested_count;
    u32    rx_regions;
} HblGsvScanCtx;

static bool hbl_is_valid_handle(Handle h) {
    return h != 0u && (h & 0xC0000000u) == 0u && (h & 0x7FFFu) != 0u && (h >> 15) != 0u;
}

static bool hbl_is_own_handle(Handle h) {
    if (h == g_sm_proxy_h || h == g_fs_root_h) return true;
    if (g_hbl_thr_started && h == g_hbl_thr.handle) return true;
    if (serviceIsActive(&g_relay_srv) && h == g_relay_srv.session) return true;
    if (serviceIsActive(&g_usb_ctrl_srv) && h == g_usb_ctrl_srv.session) return true;
    return false;
}

static bool hbl_verify_gsv1_handle(HblGsvScanCtx* ctx, Handle cand) {
    if (ctx->tested_count >= HBL_MAX_VERIFY_PROBES) return false;
    if (!hbl_is_valid_handle(cand) || hbl_is_own_handle(cand)) return false;
    for (u32 i = 0; i < ctx->tested_count; i++) {
        if (ctx->tested[i] == cand) return false;
    }
    ctx->tested[ctx->tested_count++] = cand;
    u64 psz = 0;
    Result rc = gsv1_get_pool_size_453(cand, S2_HBL_CAP_W, S2_HBL_CAP_H, 3u, &psz);
    if (rc == 0x280F3u) return true;
    return R_SUCCEEDED(rc) && psz >= 0x800000ULL && psz <= 0x2000000ULL;
}

static bool hbl_is_ret_insn(u32 insn) {
    return insn == 0xD65F03C0u; /* RET (allow early-return RETAB inside functions) */
}

static bool hbl_is_bl_insn(u32 insn) {
    return (insn & 0xFC000000u) == 0x94000000u; /* BL */
}

static bool hbl_is_frame_prologue(u32 insn) {
    return (insn & 0xFFE07FFFu) == 0xA9A07BFDu; /* STP x29, x30, [sp, #-N]! */
}

static bool hbl_insn_writes_gpr(u32 insn, u32 rd) {
    if (rd >= 31u) return false;
    if (hbl_is_bl_insn(insn) || (insn & 0xFFFFFC1Fu) == 0xD63F0000u) {
        return rd < 19u || rd == 30u;
    }
    if ((insn & 0xFC000000u) == 0x14000000u || /* B */
        (insn & 0xFF000010u) == 0x54000000u || /* B.cond */
        (insn & 0x7E000000u) == 0x34000000u || /* CBZ/CBNZ */
        (insn & 0x7E000000u) == 0x36000000u || /* TBZ/TBNZ */
        (insn & 0xFE000000u) == 0xD6000000u) { /* BR/RET/RETAB/etc */
        return false;
    }
    if ((insn & 0xFFE00000u) == 0xD5000000u) {
        return false;
    }
    if ((insn & 0x3E400000u) == 0x28000000u) {
        return ((insn & 0x00800000u) != 0u) && (((insn >> 5) & 0x1Fu) == rd);
    }
    if ((insn & 0x3E400000u) == 0x28400000u) {
        if ((insn & 0x1Fu) == rd || ((insn >> 10) & 0x1Fu) == rd) return true;
        return ((insn & 0x00800000u) != 0u) && (((insn >> 5) & 0x1Fu) == rd);
    }
    if ((insn & 0x3EC00000u) == 0x38000000u) {
        bool is_wb = (insn & 0x01200400u) == 0x00000400u;
        return is_wb && (((insn >> 5) & 0x1Fu) == rd);
    }
    if ((insn & 0x3F200400u) == 0x38000400u) {
        if (((insn >> 5) & 0x1Fu) == rd) return true;
    }
    return (insn & 0x1Fu) == rd;
}

static void hbl_get_func_window(const u32* code, size_t n_insns, size_t center,
                                size_t max_back, size_t max_fwd,
                                size_t* out_start, size_t* out_end) {
    size_t min_start = (center > max_back) ? (center - max_back) : 0u;
    size_t s = center;
    while (s > min_start) {
        if (hbl_is_frame_prologue(code[s])) break;
        if (hbl_is_ret_insn(code[s - 1u])) break;
        s--;
    }
    size_t max_end = (center + max_fwd < n_insns) ? (center + max_fwd) : n_insns;
    size_t e = center + 1u;
    while (e < max_end) {
        if (hbl_is_ret_insn(code[e]) || hbl_is_frame_prologue(code[e])) break;
        e++;
    }
    *out_start = s;
    *out_end   = e;
}

static bool hbl_test_rw_addr(HblGsvScanCtx* ctx, u64 target, bool allow_deref,
                             const volatile Handle** out_ptr, Handle* out_h) {
    if (ctx->tested_count >= HBL_MAX_VERIFY_PROBES) return false;
    if (target == 0ULL || (target & 3ULL) != 0ULL) return false;
    MemoryInfo mi = {0};
    u32 pi = 0;
    if (R_FAILED(svcQueryMemory(&mi, &pi, target))) return false;
    if ((mi.perm & Perm_R) == 0u) return false;
    if (target < mi.addr || target + 8ULL > mi.addr + mi.size) return false;

    u64 avail = (mi.addr + mi.size) - target;
    if ((mi.perm & Perm_Rw) == Perm_Rw) {
        const u32* p = (const u32*)(uintptr_t)target;
        static const u32 kOffs[] = { 0u, 1u, 2u, 4u, 6u, 8u };
        for (size_t i = 0; i < sizeof(kOffs) / sizeof(kOffs[0]); i++) {
            u32 idx = kOffs[i];
            if ((u64)(idx + 1u) * 4ULL > avail) break;
            Handle h = (Handle)p[idx];
            if (hbl_verify_gsv1_handle(ctx, h)) {
                *out_ptr = (const volatile Handle*)&p[idx];
                *out_h   = h;
                return true;
            }
        }
    }
    if (allow_deref && (target & 7ULL) == 0ULL && avail >= 8ULL) {
        u64 sub = *(const u64*)(uintptr_t)target;
        if (sub >= 0x100000ULL && sub != target) {
            return hbl_test_rw_addr(ctx, sub, false, out_ptr, out_h);
        }
    }
    return false;
}

static bool hbl_scan_window_adrp(HblGsvScanCtx* ctx, const u32* code, u64 base, size_t n_insns,
                                 size_t center, const volatile Handle** out_ptr, Handle* out_h) {
    size_t start = 0, end = 0;
    hbl_get_func_window(code, n_insns, center, 48u, 48u, &start, &end);
    for (size_t i = start; i < end && ctx->tested_count < HBL_MAX_VERIFY_PROBES; i++) {
        u32 insn = code[i];
        if ((insn & 0x9F000000u) != 0x90000000u) continue; /* ADRP */
        u32 rd = insn & 0x1Fu;
        if (rd == 31u) continue;
        s64 immhi = (s32)((insn >> 5) & 0x7FFFFu);
        if (immhi & 0x40000LL) immhi |= ~0x7FFFFLL;
        u64 immlo = (u64)((insn >> 29) & 3u);
        u64 pc    = base + (u64)i * 4ULL;
        u64 page  = (pc & ~0xFFFULL) + (u64)(((immhi << 2) | (s64)immlo) << 12);
        size_t j_end = (i + 12u < end) ? (i + 12u) : end;
        for (size_t j = i + 1u; j < j_end && ctx->tested_count < HBL_MAX_VERIFY_PROBES; j++) {
            u32 insn2 = code[j];
            if (hbl_is_ret_insn(insn2) || hbl_is_frame_prologue(insn2)) break;
            u32 rn = (insn2 >> 5) & 0x1Fu;
            if (rn == rd) {
                u64 target = 0;
                bool deref = false;
                if ((insn2 & 0xFF800000u) == 0x91000000u) {
                    u32 imm12 = (insn2 >> 10) & 0xFFFu;
                    u32 shift = (insn2 >> 22) & 1u;
                    target = page + ((u64)imm12 << (shift ? 12u : 0u));
                    deref = true;
                } else if ((insn2 & 0xFFC00000u) == 0xF9400000u) {
                    target = page + (((u64)((insn2 >> 10) & 0xFFFu)) << 3);
                    deref = true;
                } else if ((insn2 & 0xFFC00000u) == 0xB9400000u || (insn2 & 0xFFC00000u) == 0xB9000000u) {
                    target = page + (((u64)((insn2 >> 10) & 0xFFFu)) << 2);
                }
                if (target != 0ULL && hbl_test_rw_addr(ctx, target, deref, out_ptr, out_h)) return true;
            }
            if (hbl_insn_writes_gpr(insn2, rd)) break;
        }
    }
    return false;
}

static bool hbl_has_mrs_tpidrro(const u32* code, size_t n_insns, size_t center) {
    size_t s = 0, e = 0;
    hbl_get_func_window(code, n_insns, center, 48u, 48u, &s, &e);
    for (size_t k = s; k < e; k++) {
        if ((code[k] & 0xFFFFFFE0u) == 0xD53BD060u) return true;
    }
    return false;
}

static bool hbl_match_mov_exact_14(const u32* code, size_t n_insns, size_t i) {
    u32 insn = code[i];
    u32 rd = insn & 0x1Fu;
    if (rd == 31u) return false;
    u32 seen = 0u;
    if ((insn & 0x7FFFFFE0u) == 0x52800280u)      seen = 1u;
    else if ((insn & 0xFFFFFFE0u) == 0xD2C00180u) seen = 2u;
    else if ((insn & 0xFFFFFFE0u) == 0xD2F00000u) seen = 4u;
    else return false;
    size_t end = (i + 12u < n_insns) ? (i + 12u) : n_insns;
    for (size_t j = i + 1u; j < end; j++) {
        u32 insn2 = code[j];
        if (hbl_is_ret_insn(insn2) || hbl_is_frame_prologue(insn2)) break;
        if ((insn2 & 0x1Fu) == rd) {
            u32 op = insn2 & 0xFFFFFFE0u;
            if (op == 0xF2800280u)      { seen |= 1u; if (seen == 7u) return true; continue; }
            else if (op == 0xF2C00180u) { seen |= 2u; if (seen == 7u) return true; continue; }
            else if (op == 0xF2F00000u) { seen |= 4u; if (seen == 7u) return true; continue; }
        }
        if (hbl_insn_writes_gpr(insn2, rd)) break;
    }
    return false;
}

static bool hbl_find_nro_gsv1_runtime(const volatile Handle** out_ptr, Handle* out_h,
                                      const char** out_src, u32* out_diag) {
    *out_ptr = NULL;
    *out_h   = INVALID_HANDLE;
    *out_src = "GSVT_11";

    HblGsvScanCtx ctx;
    memset(&ctx, 0, sizeof(ctx));

    MemoryInfo self_mi = {0};
    u32 self_pi = 0;
    svcQueryMemory(&self_mi, &self_pi, (u64)(uintptr_t)&s2HblH264Start);

    u64 addr = 0;
    while (ctx.tested_count < HBL_MAX_VERIFY_PROBES &&
           atomic_load(&g_hbl_running) && !atomic_load(&g_session_abort)) {
        MemoryInfo mi = {0};
        u32 pi = 0;
        if (R_FAILED(svcQueryMemory(&mi, &pi, addr))) break;
        u64 next = mi.addr + mi.size;
        if (next <= addr) break;
        addr = next;

        if ((mi.type != MemType_CodeStatic &&
             mi.type != MemType_ModuleCodeStatic) ||
            (mi.perm & Perm_Rx) != Perm_Rx || mi.size < 0x1000ULL) {
            continue;
        }
        if (self_mi.size != 0 && mi.addr == self_mi.addr) continue;

        ctx.rx_regions++;
        const u32* code = (const u32*)(uintptr_t)mi.addr;
        size_t n_insns  = (size_t)(mi.size / 4ULL);

        for (size_t i = 0; i + 2u < n_insns && ctx.tested_count < HBL_MAX_VERIFY_PROBES; i++) {
            if ((i & 0xFFu) == 0u &&
                (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort))) {
                if (out_diag) *out_diag = (ctx.rx_regions << 16) | ctx.tested_count;
                return false;
            }
            u32 insn = code[i];
            /* Pattern 1: libounce gsvInitialize 0x280f3 check (any static code image) */
            if ((insn & 0xFFFFFC00u) == 0x5140A000u && (code[i + 1u] & 0xFFFFFC00u) == 0x7103CC00u) {
                if (hbl_scan_window_adrp(&ctx, code, mi.addr, n_insns, i, out_ptr, out_h)) {
                    *out_src = "RT_280F3";
                    if (out_diag) *out_diag = (ctx.rx_regions << 16) | ctx.tested_count;
                    return true;
                }
            }
            /* Pattern 2: exact 0081 user_init 0x8000000c00000014 + MRS tpidrro_el0 */
            if (hbl_match_mov_exact_14(code, n_insns, i) && hbl_has_mrs_tpidrro(code, n_insns, i)) {
                if (hbl_scan_window_adrp(&ctx, code, mi.addr, n_insns, i, out_ptr, out_h)) {
                    *out_src = "RT_PAT14";
                    if (out_diag) *out_diag = (ctx.rx_regions << 16) | ctx.tested_count;
                    return true;
                }
            }
            /* Pattern 3: 64-bit literal pool entry for 0x8000000c00000014 or 0x800000000000001b */
            if (insn == 0x00000014u || insn == 0x0000001bu) {
                u64 val = (u64)insn | ((u64)code[i + 1u] << 32);
                if (val == 0x8000000c00000014ULL || val == 0x800000000000001bULL) {
                    u64 lit_pc = mi.addr + (u64)i * 4ULL;
                    size_t ls = (i > 131072u) ? (i - 131072u) : 0u;
                    size_t le = (i + 131072u < n_insns) ? (i + 131072u) : n_insns;
                    for (size_t k = ls; k < le && ctx.tested_count < HBL_MAX_VERIFY_PROBES; k++) {
                        if ((k & 0xFFu) == 0u &&
                            (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort))) {
                            if (out_diag) *out_diag = (ctx.rx_regions << 16) | ctx.tested_count;
                            return false;
                        }
                        u32 ci = code[k];
                        if ((ci & 0xFF000000u) != 0x58000000u) continue;
                        s32 imm19 = (s32)((ci >> 5) & 0x7FFFFu);
                        if (imm19 & 0x40000) imm19 |= (s32)0xFFF80000u;
                        if (mi.addr + (u64)k * 4ULL + (u64)((s64)imm19 << 2) == lit_pc &&
                            hbl_has_mrs_tpidrro(code, n_insns, k)) {
                            if (hbl_scan_window_adrp(&ctx, code, mi.addr, n_insns, k, out_ptr, out_h)) {
                                *out_src = "RT_LIT14";
                                if (out_diag) *out_diag = (ctx.rx_regions << 16) | ctx.tested_count;
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    if (out_diag) *out_diag = (ctx.rx_regions << 16) | ctx.tested_count;
    return false;
}

static void wait_reuse_fence(void* tls, bool gsv1_borrowed, Handle gsv1_user,
                             Handle owned_sync, bool* borrowed_sync_broken,
                             Handle enc_creator, Handle enc_svc, Handle enc_ev,
                             Handle tmem_work, Handle tmem_pool1,
                             PocSyncFence* fence) {
    if (!fence) return;
    if (fence->syncpt_id_inv == 0u && fence->fence_type == 0u && fence->threshold == 0ULL)
        return;
    if (fence->fence_type > 1u) {
        memset(fence, 0, sizeof(*fence));
        return;
    }

    Handle sync_h = INVALID_HANDLE;
    if (!gsv1_borrowed) {
        sync_h = owned_sync;
    } else if (borrowed_sync_broken && !*borrowed_sync_broken) {
        read_nro_borrowed_gsv_sync(&sync_h);
        if (!hbl_is_valid_handle(sync_h) || hbl_is_own_handle(sync_h) ||
            sync_h == gsv1_user || sync_h == enc_creator || sync_h == enc_svc ||
            sync_h == enc_ev || sync_h == tmem_work || sync_h == tmem_pool1) {
            sync_h = INVALID_HANDLE;
        }
    }
    if (sync_h == INVALID_HANDLE)
        return;

    /* Firmware-verified 0084:0x8a6f0 -> 0x89f80 -> 0x862a0: TIPC 0x77 ReadCounter is
     * strictly read-only, mutex-protected, requires no 0x25 event-slot config, and safe
     * on both our owned SyncSession (GSVT_11) and a borrowed NRO g_gsvSync handle. */
    const u64 start_tick = armGetSystemTick();
    for (;;) {
        if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort) ||
            !is_gsv1_handle_live(gsv1_borrowed, gsv1_user)) {
            break;
        }
        if (gsv1_borrowed) {
            Handle cur_sync = INVALID_HANDLE;
            read_nro_borrowed_gsv_sync(&cur_sync);
            if (cur_sync != sync_h)
                break;
        }

        poc_pack_quick_read_syncpt(tls, fence->syncpt_id_inv);
        Result src = svcSendSyncRequest(sync_h);
        if (R_FAILED(src)) {
            if (gsv1_borrowed && borrowed_sync_broken)
                *borrowed_sync_broken = true;
            break;
        }
        if ((poc_tls_get_u64(tls, 0x00) & 0xFFFFULL) != 0x77ULL) {
            if (gsv1_borrowed && borrowed_sync_broken)
                *borrowed_sync_broken = true;
            break;
        }
        u64 counter = 0;
        u32 sres = poc_parse_quick_read_syncpt(tls, &counter);
        if (sres != 0u) {
            if (gsv1_borrowed && borrowed_sync_broken && sres != 0x100F3u)
                *borrowed_sync_broken = true;
            break;
        }

        bool reached = (counter == UINT64_MAX) ||
                       (fence->fence_type == 1u
                            ? (counter >= fence->threshold)
                            : ((s32)((u32)counter - (u32)fence->threshold) >= 0));
        if (reached) {
            memset(fence, 0, sizeof(*fence));
            return;
        }
        if (armTicksToNs(armGetSystemTick() - start_tick) >= S2_ENC_REUSE_WAIT_NS)
            break;
        svcSleepThread(S2_ENC_REUSE_POLL_NS);
    }
}

typedef enum {
    HBL_SESS_ERR          = 0,
    HBL_SESS_CLEAN        = 1,
    HBL_SESS_RES_MISMATCH = 2,
    HBL_SESS_SUSPENDED    = 3,
    HBL_SESS_NRO_EXITED   = 4,
    HBL_SESS_RETRY        = 5,
} HblSessionExit;

static bool recover_from_suspend_in_place(void* tls, bool gsv1_borrowed, Handle gsv1_user,
                                          Handle enc_svc, u8* out_buf, size_t* enc_out_cap_io,
                                          u32* active_bitrate_io, u32* cur_enc_bitrate_io,
                                          u32* last_seq_io, u64* last_active_tick_io,
                                          bool* out_clean_disconnect, bool* out_nro_exited,
                                          const char** out_stage) {
    /* 1. Silently discard all stale pre-HOME packets from 0081 (ZERO SUBMIT_H264 calls). */
    if (!discard_stale_h264(tls, enc_svc, out_buf, enc_out_cap_io)) {
        if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
            *out_nro_exited = true;
            *out_stage = "GSV1_DEAD";
        } else {
            *out_stage = "SUSP_DRAIN";
        }
        return false;
    }
    /* 2. 160 ms settle (16 x 10 ms) checking abort/focus/handle so closing apps never flash or pull NV12. */
    for (int i = 0; i < 16; i++) {
        if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) {
            *out_stage = "SUSP_ABORT";
            return false;
        }
        if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
            *out_nro_exited = true;
            *out_stage = "GSV1_DEAD";
            return false;
        }
        svcSleepThread(10000000ULL);
    }
    /* 3. Discard any residual pre-HOME packet completed during settle. */
    if (!discard_stale_h264(tls, enc_svc, out_buf, enc_out_cap_io)) {
        if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
            *out_nro_exited = true;
            *out_stage = "GSV1_DEAD";
        } else {
            *out_stage = "SUSP_DRAIN2";
        }
        return false;
    }
    if (g_csd_len == 0u) {
        *out_stage = "SUSP_NO_CSD";
        return false;
    }
    /* 4. Confirm viewer is still connected. */
    u32 active = 0u;
    if (R_FAILED(relay_poll_viewer(&active)) || active == 0u) {
        *out_clean_disconnect = true;
        *out_stage = "VIEWER_DISC";
        return false;
    }
    /* 5. Sync any bitrate change made while suspended and force immediate IDR (CSD prepended on IDR). */
    S2RelayConfigOut cfg;
    if (R_SUCCEEDED(relay_get_config(&cfg)) &&
        cfg.bitrate_bps >= 2000000u && cfg.bitrate_bps <= 100000000u) {
        *active_bitrate_io = cfg.bitrate_bps;
    }
    u32 desired_bitrate = *active_bitrate_io;
    if (hbl_set_dynamic_bitrate_7f(tls, enc_svc, desired_bitrate, true) != 0u) {
        *out_stage = "SUSP_7F";
        return false;
    }
    *cur_enc_bitrate_io  = desired_bitrate;
    *last_seq_io         = 0u; /* Bypasses WAIT_SLOT stale_wake and refreshes g_tmem_lease_tick */
    *last_active_tick_io = armGetSystemTick();
    return true;
}

static HblSessionExit stream_hbl_h264_session(void) {
    void* tls = armGetTls();
    Result rc = 0;
    u32 ipc_res = 0;
    const char* fail_stage = "OK";
    const char* handle_src = "GSVT_11";
    bool clean_disconnect = false;
    bool res_mismatch = false;
    bool suspended = false;
    bool nro_exited = false;
    bool fast_retry = false;
    u32  frames_submitted = 0u;

    /* 0081 (pool=1, borrowed or GSVT_11) for Hardware NVENC H.264;
     * 003a owns 32 MiB work + 10 MiB 3-slot NV12 TransferMemory via ACQUIRE_TMEM/WAIT_SLOT (0 B dynamic hbl heap). */
    Handle gsv1_root = INVALID_HANDLE, gsv1_user = INVALID_HANDLE, owned_sync = INVALID_HANDLE;
    Handle enc_creator = INVALID_HANDLE, enc_svc = INVALID_HANDLE, enc_ev = INVALID_HANDLE;
    Handle tmem_work = INVALID_HANDLE, tmem_pool1 = INVALID_HANDLE;
    S2RelayTmemOut tmem_info = {0};

    u32 mp_enc = 0, enc_img_id = 0, req_out_size = 0;
    u64 pool1_sz = 0;
    bool gsv1_borrowed = false, tmem_acquired = false;
    bool enc_opened = false, enc_inited = false, enc_started = false;
    bool borrowed_sync_broken = false;
    bool out_too_small_logged = false;
    PocSyncFence slot_reuse[S2_HBL_MAX_SLOTS];
    memset(slot_reuse, 0, sizeof(slot_reuse));

    /* --- 1. Acquire 0081 UserSession: borrow from Switch 2 NRO's g_gsvSrv if available, else gsv:t cmd 0x11 --- */
    Handle borrowed_gsv1 = INVALID_HANDLE;
    bool has_gsv_ptr = false;
    read_nro_borrowed_gsv1(&borrowed_gsv1, &handle_src, &has_gsv_ptr);
    bool ever_had_gsv_ptr = has_gsv_ptr;
    if (has_gsv_ptr && borrowed_gsv1 == INVALID_HANDLE) {
        /* Give a freshly started Switch 2 NRO up to 10s to finish gsvInitialize() + _gsvBootstrapRoot.
         * Never fall back to GSVT_11 when has_gsv_ptr is true, or we steal 0081's 1-slot pool. */
        for (int w = 0; w < 1000 && atomic_load(&g_hbl_running) && !atomic_load(&g_session_abort); w++) {
            svcSleepThread(10000000ULL);
            read_nro_borrowed_gsv1(&borrowed_gsv1, &handle_src, &has_gsv_ptr);
            if (!has_gsv_ptr || borrowed_gsv1 != INVALID_HANDLE) break;
            if (((w + 1) % 50) == 0) {
                u32 active = 0u;
                if (R_FAILED(relay_poll_viewer(&active)) || active == 0u) {
                    fail_stage = "VIEWER_DISC";
                    clean_disconnect = true;
                    goto cleanup;
                }
            }
        }
    }
    if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) {
        fail_stage = "ABORT_INIT";
        goto cleanup;
    }

    if (borrowed_gsv1 != INVALID_HANDLE) {
        /* libounce gsvInitialize() already ran 0x14 (perm=7) + 0x1b (bind_proc) on g_gsvSrv! */
        gsv1_user = borrowed_gsv1;
        gsv1_borrowed = true;
    } else if (has_gsv_ptr || ever_had_gsv_ptr) {
        /* Switch 2 NRO has g_gsvSrv (DYNSYM/BSS_SCAN) but did not populate it in time: never touch GSVT_11. */
        fail_stage = "WAIT_GSV1";
        goto cleanup;
    } else {
        /* Grace delay (2.5s from NRO load): NEVER steal 0080's 1-slot GSV pool while a new NRO is initializing GPU! */
        u64 load_tick = 0;
        mutexLock(&g_nro_lock);
        load_tick = g_nro_load_tick;
        mutexUnlock(&g_nro_lock);
        while (load_tick != 0ULL && atomic_load(&g_hbl_running) && !atomic_load(&g_session_abort)) {
            u64 elapsed_ns = armTicksToNs(armGetSystemTick() - load_tick);
            if (elapsed_ns >= 2500000000ULL) break;
            svcSleepThread(50000000ULL);
        }
        if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) {
            fail_stage = "ABORT_GRACE";
            goto cleanup;
        }

        handle_src = "GSVT_11";
        if (R_FAILED(rc = sm_proxy_get_service(POC_GSV_T_SERVICE, &gsv1_root))) { fail_stage = "SM_GSVT"; goto cleanup; }
        u64 cookie1 = 0;
        poc_pack_gsv_t_open(tls, 1u /* pool=1 -> 0081 */, POC_GSV_T_PARAM5_FULL);
        rc = svcSendSyncRequest(gsv1_root);
        ipc_res = R_SUCCEEDED(rc) ? poc_parse_gsv_t_open(tls, &gsv1_user, &cookie1) : 1;
        if (R_SUCCEEDED(rc) && ipc_res == 0x200F3u) {
            /* NRO (or a shared lib it loaded) already holds 0081 in this PID: scan safely & borrow its handle! */
            close_tipc(&gsv1_root);
            const volatile Handle* rt_ptr = NULL;
            Handle rt_h = INVALID_HANDLE;
            const char* rt_src = "GSVT_11";
            u32 rt_diag = 0;
            if (hbl_find_nro_gsv1_runtime(&rt_ptr, &rt_h, &rt_src, &rt_diag) && rt_h != INVALID_HANDLE) {
                if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) {
                    fail_stage = "ABORT_SCAN";
                    goto cleanup;
                }
                mutexLock(&g_nro_lock);
                if (g_nro_active) {
                    g_nro_gsv_srv_ptr = rt_ptr;
                    g_nro_source_tag  = rt_src;
                }
                mutexUnlock(&g_nro_lock);
                gsv1_user     = rt_h;
                gsv1_borrowed = true;
                handle_src    = rt_src;
                ipc_res       = 0;
            } else {
                ipc_res    = rt_diag;
                fail_stage = (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort))
                           ? "ABORT_SCAN" : "GSVT_11_200F3";
                goto cleanup;
            }
        } else if (R_FAILED(rc) || ipc_res != 0) {
            fail_stage = "GSVT_11";
            goto cleanup;
        } else {
            u64 gsv_res = 0;
            svcGetInfo(&gsv_res, 0x1f, CUR_PROCESS_HANDLE, 0);
            if (gsv_res == 0) gsv_res = 0x1200000ULL;

            /* 0081 user_init IS cmd 0x14 (perm_flags=7 enables VideoEncoder) */
            poc_pack_0081_user_init(tls, POC_CUR_PROCESS_HANDLE, cookie1, gsv_res);
            rc = svcSendSyncRequest(gsv1_user);
            ipc_res = R_SUCCEEDED(rc) ? poc_parse_result(tls) : 1;
            if (R_FAILED(rc) || ipc_res != 0) { fail_stage = "USER_INIT_14"; goto cleanup; }
            poc_pack_user_bind_proc(tls, POC_CUR_PROCESS_HANDLE);
            rc = svcSendSyncRequest(gsv1_user);
            ipc_res = R_SUCCEEDED(rc) ? poc_parse_result(tls) : 1;
            if (R_FAILED(rc) || ipc_res != 0) { fail_stage = "USER_BIND_1B"; goto cleanup; }

            /* Optional SyncSession on our OWN GSVT_11 gsv1_user (0081:0x44560: 1 per root;
             * NEVER call 0xda on borrowed gsv1_user or we conflict with the NRO's single slot!). */
            if (R_SUCCEEDED(tipc_call_0(gsv1_user, 0xd9))) {
                (void)tipc_call_0_move(gsv1_user, 0xda, &owned_sync);
            }
        }
    }

    /* --- 2. Hardware NVENC H.264 VideoEncoder on 0081 (borrowed g_gsvSrv or GSVT_11 fallback) --- */
    {
        int max_3fa_tries = gsv1_borrowed ? 10 : 1;
        for (int attempt = 0; attempt < max_3fa_tries; attempt++) {
            if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
                rc = KERNELRESULT(InvalidHandle);
                fail_stage = "GSV1_DEAD";
                nro_exited = true;
                goto cleanup;
            }
            rc = tipc_call_0_move(gsv1_user, 0x3fa, &enc_creator);
            if (R_SUCCEEDED(rc)) break;
            if (!gsv1_borrowed || ((u32)rc != 0x2f3u && (u32)rc != 0x280f3u)) break;
            if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) break;
            svcSleepThread(50000000ULL);
        }
        if (R_FAILED(rc) || enc_creator == INVALID_HANDLE) { fail_stage = "ENC_3FA"; goto cleanup; }
    }
    enc_opened = true;
    if (R_FAILED(rc = tipc_call_0_move(enc_creator, 0x11, &enc_svc)))    { fail_stage = "ENC_11";  goto cleanup; }

    /* Lease 003a-owned 32 MiB work + 10 MiB 3-slot NV12 TransferMemory (0 B dynamic hbl heap) */
    rc = relay_acquire_tmem(&tmem_info, &tmem_work, &tmem_pool1);
    if (R_FAILED(rc)) {
        if (rc == MAKERESULT(Module_Libnx, LibnxError_NotInitialized)) {
            fail_stage = "VIEWER_DISC";
            clean_disconnect = true;
        } else {
            fail_stage = "ACQ_TMEM";
            if (rc == MAKERESULT(Module_Libnx, LibnxError_AlreadyInitialized)) {
                fast_retry = true;
            }
        }
        goto cleanup;
    }
    tmem_acquired = true;
    if (tmem_work == INVALID_HANDLE || tmem_pool1 == INVALID_HANDLE ||
        tmem_info.work_size == 0u || tmem_info.pool_size == 0u ||
        tmem_info.num_slots == 0u || tmem_info.slot_stride == 0u) {
        fail_stage = "TMEM_BAD";
        goto cleanup;
    }

    poc_pack_enc_attach_tmem(tls, tmem_work, (size_t)tmem_info.work_size, 0u);
    rc = svcSendSyncRequest(enc_svc);
    ipc_res = R_SUCCEEDED(rc) ? poc_parse_result(tls) : 1;
    if (R_FAILED(rc) || ipc_res != 0) { fail_stage = "ENC_74"; goto cleanup; }
    close_raw(&tmem_work); /* 0081 & 003a hold their own KTransferMemory refs; free donor handle immediately */
    enc_inited = true;

    u32 active_bitrate = S2_HBL_BITRATE;
    {
        S2RelayConfigOut cfg;
        if (R_SUCCEEDED(relay_get_config(&cfg)) && cfg.bitrate_bps >= 2000000u && cfg.bitrate_bps <= 100000000u) {
            active_bitrate = cfg.bitrate_bps;
        }
    }

    /* Match OunceDVR stream_ipc.c:368-426 proven 0x75 Configure params */
    static const char kMimeAvc[16] __attribute__((aligned(16))) = "video/avc";
    PocEncoderConfig ecfg;
    memset(&ecfg, 0, sizeof(ecfg));
    ecfg.width           = S2_HBL_CAP_W;
    ecfg.height          = S2_HBL_CAP_H;
    ecfg.target_bitrate  = active_bitrate;
    ecfg.bitrate_mode    = 0u;
    ecfg.quality_qp      = 0;
    ecfg.profile         = 4u;                              /* High */
    ecfg.level           = 0x2000u;                         /* L5.0 */
    ecfg.hw_preset_level = 4u;                              /* UltraFast (Nintendo lrp 1080p60 preset; 1 ref frame) */
    ecfg.idr_interval    = 60;
    ecfg.low_buffer      = 1u;
    /* 0081:0xbcdd0 param_2[0xe] (+0x38) = VirtualBufferSize in bits; cap <= 8 Mbits (1 MB) */
    ecfg.max_bitrate     = (int32_t)hbl_calc_vbv_bits(active_bitrate);
    poc_pack_enc_configure(tls, kMimeAvc, 10u, &ecfg);
    rc = svcSendSyncRequest(enc_svc);
    ipc_res = R_SUCCEEDED(rc) ? poc_parse_result(tls) : 1;
    if (R_FAILED(rc) || ipc_res != 0) { fail_stage = "ENC_75"; goto cleanup; }

    if (R_FAILED(rc = tipc_call_0_move(enc_svc, 0x14, &enc_ev)) || enc_ev == INVALID_HANDLE) { fail_stage = "ENC_14"; goto cleanup; }
    if (R_FAILED(rc = tipc_enc_outsize_76(enc_svc, &req_out_size))) { fail_stage = "ENC_76"; goto cleanup; }
    if (R_FAILED(rc = tipc_call_0(enc_svc, 0x15)))               { fail_stage = "ENC_15"; goto cleanup; }
    enc_started = true;

    /* 3-slot NV12 Pitch-Linear EncodeImagePool on 0081 backed by 003a-owned tmem_pool1 */
    if (!is_gsv1_handle_live(gsv1_borrowed, gsv1_user)) { rc = KERNELRESULT(InvalidHandle); fail_stage = "GSV1_DEAD"; nro_exited = true; goto cleanup; }
    if (R_FAILED(rc = gsv1_get_pool_size_453(gsv1_user, S2_HBL_CAP_W, S2_HBL_CAP_H, tmem_info.num_slots, &pool1_sz)) ||
        pool1_sz == 0 || pool1_sz > (u64)tmem_info.pool_size) { fail_stage = "ENC_453"; goto cleanup; }

    if (!is_gsv1_handle_live(gsv1_borrowed, gsv1_user)) { rc = KERNELRESULT(InvalidHandle); fail_stage = "GSV1_DEAD"; nro_exited = true; goto cleanup; }
    poc_pack_alloc_mempool(tls, 3u, (size_t)tmem_info.pool_size);
    rc = svcSendSyncRequest(gsv1_user);
    ipc_res = R_SUCCEEDED(rc) ? poc_parse_u32_reply(tls, &mp_enc) : 1;
    if (R_FAILED(rc) || ipc_res != 0 || mp_enc == 0) { fail_stage = "MP_ENC"; goto cleanup; }
    poc_pack_map_mempool_tmem(tls, tmem_pool1, mp_enc, (size_t)tmem_info.pool_size, 0ULL);
    rc = svcSendSyncRequest(gsv1_user);
    ipc_res = R_SUCCEEDED(rc) ? poc_parse_result(tls) : 1;
    if (R_FAILED(rc) || ipc_res != 0) { fail_stage = "MAP_ENC"; goto cleanup; }
    close_raw(&tmem_pool1); /* 0081 & 003a hold their own KTransferMemory refs; free donor handle immediately */
    if (R_FAILED(rc = gsv1_create_pool_403(gsv1_user, S2_HBL_CAP_W, S2_HBL_CAP_H, tmem_info.num_slots, mp_enc, &enc_img_id)) ||
        enc_img_id == 0) { fail_stage = "ENC_403"; goto cleanup; }

    /* --- 3. Zero-copy WAIT_SLOT from 003a -> 0081 NVENC -> SUBMIT_H264 --- */
    u8* out_buf = g_hbl_out_stage + S2_HBL_CSD_HEADROOM;
    size_t enc_out_cap = S2_HBL_OUT_STAGE_CAP;
    if (req_out_size > 0u) {
        size_t req_aligned = ((size_t)req_out_size + 0xFFFu) & ~(size_t)0xFFFu;
        if (req_aligned > 0u && req_aligned < enc_out_cap) {
            enc_out_cap = req_aligned;
        }
    }

    g_csd_len = 0;
    u32 last_seq = 0u;
    u32 slot_idx = 0u;
    u32 busy_streak = 0u;
    u64 session_start_tick = armGetSystemTick();
    u64 last_active_tick = session_start_tick;
    const u64 suspend_gap_ticks = armNsToTicks(500000000ULL); /* 500 ms (HOME/X->Close in-place suspend guard) */
    bool use_live_cfg = true;
    u32 cur_enc_bitrate = active_bitrate;
    bool bitrate_scaled_high_fps = false;
    u64 last_measured_fps = 60ULL;
    u32 fps_win_frames = 0u;
    u64 fps_win_start_tick = session_start_tick;

    hbl_write_log("STREAM_RUNNING", handle_src, 0, req_out_size);
    while (atomic_load(&g_hbl_running) && !atomic_load(&g_session_abort)) {
        if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
            rc = KERNELRESULT(InvalidHandle);
            fail_stage = "GSV1_DEAD";
            nro_exited = true;
            break;
        }
        {
            u64 now_tick = armGetSystemTick();
            if (now_tick < last_active_tick || (now_tick - last_active_tick) >= suspend_gap_ticks) {
                suspended = true;
            } else {
                last_active_tick = now_tick;
            }
        }
        if (suspended) {
            if (recover_from_suspend_in_place(tls, gsv1_borrowed, gsv1_user, enc_svc, out_buf, &enc_out_cap,
                                              &active_bitrate, &cur_enc_bitrate, &last_seq, &last_active_tick,
                                              &clean_disconnect, &nro_exited, &fail_stage)) {
                suspended = false;
                busy_streak = 0u;
                bitrate_scaled_high_fps = false;
                fps_win_frames = 0u;
                fps_win_start_tick = last_active_tick;
                continue;
            }
            fast_retry = true;
            break;
        }

        /* Drain completed H.264 packets BEFORE WAIT_SLOT so NVENC frees input slots first */
        bool pre_wait_fatal = false;
        drain_and_relay_h264(tls, enc_svc, out_buf, &enc_out_cap, handle_src, &out_too_small_logged,
                             &last_active_tick, suspend_gap_ticks, &suspended,
                             &pre_wait_fatal, &fail_stage, &rc, &ipc_res);
        if (pre_wait_fatal) break;
        if (suspended) continue;

        u32 enc_slot = slot_idx % tmem_info.num_slots;
        if (enc_slot < S2_HBL_MAX_SLOTS) {
            wait_reuse_fence(tls, gsv1_borrowed, gsv1_user, owned_sync, &borrowed_sync_broken,
                             enc_creator, enc_svc, enc_ev, tmem_work, tmem_pool1,
                             &slot_reuse[enc_slot]);
            if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) break;
        }

        S2PullNv12Reply reply = {0};
        u32 req_slot = use_live_cfg ? (enc_slot | S2_WAIT_SLOT_FLAG_LIVE_CFG) : enc_slot;
        Result prc = relay_wait_slot(last_seq, req_slot, &reply);
        if (use_live_cfg && prc == MAKERESULT(Module_Libnx, LibnxError_BadInput)) {
            use_live_cfg = false;
            prc = relay_wait_slot(last_seq, enc_slot, &reply);
        }
        if (R_FAILED(prc)) {
            u64 fail_tick = armGetSystemTick();
            if (prc == MAKERESULT(Module_Libnx, LibnxError_NotInitialized) &&
                (fail_tick < last_active_tick || (fail_tick - last_active_tick) >= suspend_gap_ticks)) {
                suspended = true;
                continue;
            }
            rc = prc;
            if (prc == MAKERESULT(Module_Libnx, LibnxError_NotInitialized)) {
                u32 active = 0u;
                if (R_FAILED(relay_poll_viewer(&active)) || active == 0u) {
                    fail_stage = "VIEWER_DISC";
                    clean_disconnect = true;
                } else {
                    fail_stage = "WAIT_SLOT_NI";
                    fast_retry = true;
                }
            } else {
                fail_stage = "WAIT_SLOT_ERR";
            }
            break;
        }
        {
            u64 now_tick = armGetSystemTick();
            if (now_tick < last_active_tick || (now_tick - last_active_tick) >= suspend_gap_ticks) {
                suspended = true;
                continue;
            }
            last_active_tick = now_tick;
        }

        /* CRITICAL: Handle live bitrate update BEFORE checking reply.bytes == 0u (avoids static-screen spin) */
        bool cfg_dirty = (reply.stride & S2_NV12_STRIDE_CFG_DIRTY) != 0u;
        reply.stride &= ~S2_NV12_STRIDE_CFG_DIRTY;
        if (cfg_dirty) {
            S2RelayConfigOut cfg;
            if (R_SUCCEEDED(relay_get_config(&cfg)) &&
                cfg.bitrate_bps >= 2000000u && cfg.bitrate_bps <= 100000000u) {
                active_bitrate = cfg.bitrate_bps;
                u32 desired_bitrate = active_bitrate;
                if (bitrate_scaled_high_fps && last_measured_fps > 70ULL) {
                    u64 scaled = ((u64)active_bitrate * 60ULL) / last_measured_fps;
                    if (scaled < 2000000ULL) scaled = 2000000ULL;
                    if (scaled > (u64)active_bitrate) scaled = (u64)active_bitrate;
                    desired_bitrate = (u32)scaled;
                }
                if (desired_bitrate != cur_enc_bitrate) {
                    if (hbl_set_dynamic_bitrate_7f(tls, enc_svc, desired_bitrate, true) == 0u) {
                        cur_enc_bitrate = desired_bitrate;
                    }
                }
            }
        }

        if (reply.bytes != 0u && (reply.width != S2_HBL_CAP_W || reply.height != S2_HBL_CAP_H)) {
            fail_stage = "RES_MISMATCH";
            res_mismatch = true;
            break;
        }
        if (reply.bytes == 0u) {
            if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) break;
            if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
                rc = KERNELRESULT(InvalidHandle);
                fail_stage = "GSV1_DEAD";
                nro_exited = true;
                break;
            }
            bool idle_fatal = false;
            drain_and_relay_h264(tls, enc_svc, out_buf, &enc_out_cap, handle_src, &out_too_small_logged,
                                 &last_active_tick, suspend_gap_ticks, &suspended,
                                 &idle_fatal, &fail_stage, &rc, &ipc_res);
            if (idle_fatal) break;
            if (suspended) continue;
            svcSleepThread(5000000ULL);
            continue;
        }
        last_seq = reply.seq;

        bool pre_fatal = false;
        drain_and_relay_h264(tls, enc_svc, out_buf, &enc_out_cap, handle_src, &out_too_small_logged,
                             &last_active_tick, suspend_gap_ticks, &suspended,
                             &pre_fatal, &fail_stage, &rc, &ipc_res);
        if (pre_fatal) break;
        if (suspended) continue;

        u64 pts_ns = armTicksToNs(armGetSystemTick() - session_start_tick);
        bool submitted = false;
        bool fatal_enc = false;
        for (int tries = 0; tries < 20 && atomic_load(&g_hbl_running) && !atomic_load(&g_session_abort); tries++) {
            if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
                rc = KERNELRESULT(InvalidHandle);
                fail_stage = "GSV1_DEAD";
                nro_exited = true;
                fatal_enc = true;
                break;
            }
            PocEncoderSubmitFrame sub = {0};
            sub.base_surface_id = enc_img_id;
            sub.buf_idx         = enc_slot;
            sub.pts_ns          = pts_ns;
            poc_pack_enc_submit_frame(tls, &sub);
            Result src = svcSendSyncRequest(enc_svc);
            if (R_FAILED(src)) {
                rc = src;
                if (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user)) {
                    fail_stage = "GSV1_DEAD";
                    nro_exited = true;
                } else {
                    fail_stage = "ENC_7D_SVC";
                }
                fatal_enc = true;
                break;
            }
            PocSyncFence reuse_fence = {0};
            u32 sres = poc_parse_fence_reply(tls, &reuse_fence);
            if (sres == 0u) {
                if (enc_slot < S2_HBL_MAX_SLOTS) {
                    slot_reuse[enc_slot] = reuse_fence;
                }
                submitted = true;
                frames_submitted++;
                break;
            }
            if (sres == S2_ENC_RESULT_BUSY) {
                bool drain_fatal = false;
                bool got = drain_and_relay_h264(tls, enc_svc, out_buf, &enc_out_cap, handle_src, &out_too_small_logged,
                                                &last_active_tick, suspend_gap_ticks, &suspended,
                                                &drain_fatal, &fail_stage, &rc, &ipc_res);
                if (drain_fatal) {
                    fatal_enc = true;
                    break;
                }
                if (suspended) break;
                if (!got) {
                    if (enc_ev != INVALID_HANDLE) {
                        if (R_SUCCEEDED(svcWaitSynchronizationSingle(enc_ev, 5000000ULL))) {
                            svcResetSignal(enc_ev);
                        }
                    } else {
                        svcSleepThread(5000000ULL);
                    }
                }
                continue;
            }
            ipc_res = sres;
            fail_stage = "ENC_7D_IPC";
            fatal_enc = true;
            break;
        }
        if (fatal_enc) break;
        if (suspended) continue;
        {
            u64 now_tick = armGetSystemTick();
            if (now_tick < last_active_tick || (now_tick - last_active_tick) >= suspend_gap_ticks) {
                suspended = true;
                continue;
            }
            last_active_tick = now_tick;
        }
        if (!submitted) {
            if (!atomic_load(&g_hbl_running) || atomic_load(&g_session_abort)) break;
            busy_streak++;
            slot_idx++; /* Advance slot so next WAIT_SLOT never overwrites an in-flight NVENC input slot */
            if (busy_streak >= 60u) {
                fail_stage = "ENC_BUSY_STUCK";
                break;
            }
            continue;
        }
        busy_streak = 0u;
        slot_idx++;

        /* Dynamically scale 0081 target bitrate via TIPC 0x7f when FPS > 70 (120Hz overshoot guard) */
        fps_win_frames++;
        if (fps_win_frames >= 60u) {
            u64 win_end_tick = armGetSystemTick();
            u64 win_ns = armTicksToNs(win_end_tick - fps_win_start_tick);
            if (win_ns > 0ULL) {
                u64 measured_fps = ((u64)fps_win_frames * 1000000000ULL + (win_ns / 2ULL)) / win_ns;
                last_measured_fps = measured_fps;
                u32 desired_bitrate = cur_enc_bitrate;
                if (measured_fps > 70ULL) {
                    u64 scaled = ((u64)active_bitrate * 60ULL) / measured_fps;
                    if (scaled < 2000000ULL) scaled = 2000000ULL;
                    if (scaled > (u64)active_bitrate) scaled = (u64)active_bitrate;
                    desired_bitrate = (u32)scaled;
                    bitrate_scaled_high_fps = true;
                } else if (bitrate_scaled_high_fps && measured_fps <= 65ULL) {
                    desired_bitrate = active_bitrate;
                    bitrate_scaled_high_fps = false;
                }
                u32 diff = (desired_bitrate > cur_enc_bitrate)
                           ? (desired_bitrate - cur_enc_bitrate)
                           : (cur_enc_bitrate - desired_bitrate);
                if (desired_bitrate != cur_enc_bitrate &&
                    (desired_bitrate == active_bitrate || diff >= (cur_enc_bitrate / 20u))) {
                    if (hbl_set_dynamic_bitrate_7f(tls, enc_svc, desired_bitrate, false) == 0u) {
                        cur_enc_bitrate = desired_bitrate;
                    }
                }
            }
            fps_win_frames = 0u;
            fps_win_start_tick = win_end_tick;
        }

        /* Drain ready H.264 packets and relay straight to 003a (:9091) */
        bool drain_fatal = false;
        drain_and_relay_h264(tls, enc_svc, out_buf, &enc_out_cap, handle_src, &out_too_small_logged,
                             &last_active_tick, suspend_gap_ticks, &suspended,
                             &drain_fatal, &fail_stage, &rc, &ipc_res);
        if (drain_fatal) break;
        if (suspended) continue;
        last_active_tick = armGetSystemTick();
    }

cleanup:
    /* Strict teardown order so 003a can free leased tmem cleanly (never close borrowed gsv1_user!) */
    if (enc_svc != INVALID_HANDLE) {
        if (enc_started) tipc_call_0(enc_svc, 0xde);
        if (enc_inited)  tipc_call_0(enc_svc, 0x80);
        close_tipc(&enc_svc);
    }
    close_raw(&enc_ev);
    if (is_gsv1_handle_live(gsv1_borrowed, gsv1_user)) {
        bool gsv1_ok = true;
        if (enc_img_id != 0) {
            poc_pack_cmd_u32(tls, 0x404, enc_img_id);
            if (svcSendSyncRequest(gsv1_user) == KERNELRESULT(InvalidHandle)) gsv1_ok = false;
        }
        if (gsv1_ok && mp_enc != 0 && is_gsv1_handle_live(gsv1_borrowed, gsv1_user)) {
            poc_pack_cmd_u32(tls, 0x80, mp_enc);
            svcSendSyncRequest(gsv1_user);
        }
    }
    if (enc_creator != INVALID_HANDLE) {
        close_tipc(&enc_creator);
    }
    if (enc_opened && is_gsv1_handle_live(gsv1_borrowed, gsv1_user)) {
        tipc_call_0(gsv1_user, 0x3fb);
    }
    close_tipc(&owned_sync);
    bool gsv1_dead = (gsv1_borrowed && !is_gsv1_handle_live(true, gsv1_user));
    if (!gsv1_borrowed) {
        close_tipc(&gsv1_user);
    } else {
        gsv1_user = INVALID_HANDLE;
    }
    close_tipc(&gsv1_root);
    close_raw(&tmem_work);
    close_raw(&tmem_pool1);
    if (tmem_acquired) {
        relay_release_tmem();
    }

    if (!nro_exited && !clean_disconnect && !res_mismatch && gsv1_dead) {
        nro_exited = true;
        fail_stage = "GSV1_DEAD";
    }
    if (!clean_disconnect && !nro_exited && strcmp(fail_stage, "DRAIN_RELAY") == 0) {
        u32 active = 0u;
        if (rc == MAKERESULT(Module_Libnx, LibnxError_IoError) ||
            R_FAILED(relay_poll_viewer(&active)) || active == 0u) {
            clean_disconnect = true;
        } else {
            fast_retry = true;
        }
    }

    hbl_write_log(fail_stage, handle_src, rc, ipc_res);
    if (nro_exited) return HBL_SESS_NRO_EXITED;
    if (clean_disconnect) return HBL_SESS_CLEAN;
    if (res_mismatch) return HBL_SESS_RES_MISMATCH;
    if (suspended) return HBL_SESS_SUSPENDED;
    if (fast_retry || frames_submitted > 0u) return HBL_SESS_RETRY;
    return HBL_SESS_ERR;
}

static void hbl_h264_thread_main(void* arg) {
    (void)arg;
    while (atomic_load(&g_hbl_running)) {
        if (!serviceIsActive(&g_relay_srv)) {
            if (R_FAILED(relay_open_plugin(&g_relay_srv))) {
                svcSleepThread(500000000ULL);
                continue;
            }
        }
        u32 active = 0;
        if (R_FAILED(relay_poll_viewer(&active))) {
            serviceClose(&g_relay_srv);
            memset(&g_relay_srv, 0, sizeof(g_relay_srv));
            mutexLock(&g_usb_ctrl_lock);
            if (serviceIsActive(&g_usb_ctrl_srv)) {
                serviceClose(&g_usb_ctrl_srv);
                memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
            }
            mutexUnlock(&g_usb_ctrl_lock);
            svcSleepThread(500000000ULL);
            continue;
        }
        if (active != 0u) {
            mutexLock(&g_nro_lock);
            if (!g_nro_active || atomic_load(&g_session_abort)) {
                mutexUnlock(&g_nro_lock);
                svcSleepThread(10000000ULL);
                continue;
            }
            unsigned int start_gen = atomic_load(&g_nro_gen);
            atomic_store(&g_session_in_progress, true);
            mutexUnlock(&g_nro_lock);

            HblSessionExit exit_kind = stream_hbl_h264_session();
            atomic_store(&g_session_in_progress, false);

            /* Monotonic g_nro_gen + 10 ms slices prevent NotifyNroExiting+NotifyNroLoaded from being missed!
             * Reserve 5 s backoff strictly for 0-frame init errors; NRO exit / transient relay errors wake fast. */
            if (atomic_load(&g_nro_gen) == start_gen && !atomic_load(&g_session_abort)) {
                int slices_10ms = 0;
                if (exit_kind == HBL_SESS_NRO_EXITED) {
                    slices_10ms = 20;  /* <= 200 ms waiting for NotifyNroExiting + NotifyNroLoaded */
                } else if (exit_kind == HBL_SESS_SUSPENDED || exit_kind == HBL_SESS_RETRY) {
                    slices_10ms = 15;  /* 150 ms fast retry */
                } else if (exit_kind == HBL_SESS_RES_MISMATCH) {
                    slices_10ms = 100; /* 1 s */
                } else if (exit_kind == HBL_SESS_ERR) {
                    slices_10ms = 500; /* 5 s strictly for 0-frame init failures */
                }
                for (int i = 0; i < slices_10ms &&
                     atomic_load(&g_hbl_running) &&
                     !atomic_load(&g_session_abort) &&
                     atomic_load(&g_nro_gen) == start_gen; i++) {
                    svcSleepThread(10000000ULL);
                }
            }
        } else {
            svcSleepThread(100000000ULL);
        }
    }
}

Handle s2HblH264GetThreadHandle(void) {
    return g_hbl_thr_started ? g_hbl_thr.handle : INVALID_HANDLE;
}

void s2HblH264NotifyNroLoaded(const volatile Handle* gsv_srv_ptr,
                              const volatile Handle* gsv_sync_ptr,
                              const char* source_tag) {
    if (!g_hbl_thr_started) return;
    mutexLock(&g_nro_lock);
    g_nro_gsv_srv_ptr = gsv_srv_ptr;
    g_nro_gsv_sync_ptr = gsv_sync_ptr;
    g_nro_source_tag = source_tag ? source_tag : "GSVT_11";
    g_nro_load_tick = armGetSystemTick();
    g_nro_active = true;
    atomic_store(&g_session_abort, false);
    atomic_fetch_add(&g_nro_gen, 1u);
    mutexUnlock(&g_nro_lock);
}

void s2HblH264NotifyNroExiting(void) {
    if (!g_hbl_thr_started) return;
    mutexLock(&g_nro_lock);
    atomic_store(&g_session_abort, true);
    atomic_fetch_add(&g_nro_gen, 1u);
    mutexUnlock(&g_nro_lock);

    for (int i = 0; i < 1200 && atomic_load(&g_session_in_progress); i++) {
        svcSleepThread(5000000ULL);
    }

    mutexLock(&g_nro_lock);
    g_nro_active = false;
    g_nro_gsv_srv_ptr = NULL;
    g_nro_gsv_sync_ptr = NULL;
    g_nro_source_tag = "GSVT_11";
    mutexUnlock(&g_nro_lock);
}

void s2HblH264Start(Service* hen) {
    if (!hen || g_hbl_thr_started) return;

    mutexInit(&g_nro_lock);
    mutexInit(&g_usb_ctrl_lock);
    g_nro_active = false;
    g_nro_gsv_srv_ptr = NULL;
    g_nro_gsv_sync_ptr = NULL;
    g_nro_source_tag = "GSVT_11";
    atomic_store(&g_session_abort, false);
    atomic_store(&g_session_in_progress, false);

    if (R_FAILED(henGetServiceManager(hen, &g_sm_proxy_h)) || g_sm_proxy_h == INVALID_HANDLE) {
        return;
    }
    henGetFilesystemRoot(hen, &g_fs_root_h);

    /* Best-effort initial connect to OunceDVR: ALWAYS spawn hbl_h264_thread_main even if the
     * plugin is currently stopped so hot-starting OunceDVR later from hbmenu reconnects automatically! */
    HenPluginName pname;
    memset(&pname, 0, sizeof(pname));
    memcpy(pname.name, "OunceDVR", 8);
    if (R_FAILED(henOpenPlugin(hen, &pname, &g_relay_srv))) {
        memset(&g_relay_srv, 0, sizeof(g_relay_srv));
    }
    mutexLock(&g_usb_ctrl_lock);
    if (R_FAILED(henOpenPlugin(hen, &pname, &g_usb_ctrl_srv))) {
        memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
    }
    mutexUnlock(&g_usb_ctrl_lock);

    atomic_store(&g_hbl_running, true);
    if (R_SUCCEEDED(threadCreate(&g_hbl_thr, hbl_h264_thread_main, NULL, NULL, 0x10000, 0x30, -2))) {
        if (R_SUCCEEDED(threadStart(&g_hbl_thr))) {
            g_hbl_thr_started = true;
            return;
        }
        threadClose(&g_hbl_thr);
    }
    atomic_store(&g_hbl_running, false);
    mutexLock(&g_usb_ctrl_lock);
    if (serviceIsActive(&g_usb_ctrl_srv)) {
        serviceClose(&g_usb_ctrl_srv);
        memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
    }
    mutexUnlock(&g_usb_ctrl_lock);
    if (serviceIsActive(&g_relay_srv)) {
        serviceClose(&g_relay_srv);
        memset(&g_relay_srv, 0, sizeof(g_relay_srv));
    }
    close_raw(&g_fs_root_h);
    close_raw(&g_sm_proxy_h);
}

void s2HblH264SetUsbPause(bool pause) {
    if (!g_hbl_thr_started) return;
    u32 val = pause ? 1u : 0u;
    mutexLock(&g_usb_ctrl_lock);
    if (!serviceIsActive(&g_usb_ctrl_srv)) {
        if (R_FAILED(relay_open_plugin(&g_usb_ctrl_srv))) {
            memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
            mutexUnlock(&g_usb_ctrl_lock);
            return;
        }
    }
    Result rc = serviceDispatchIn(&g_usb_ctrl_srv, S2_RELAY_CMD_SET_USB_PAUSE, val);
    if (R_FAILED(rc)) {
        /* Stale session after OunceDVR hot-restart: close, reopen once, and retry */
        serviceClose(&g_usb_ctrl_srv);
        memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
        if (R_SUCCEEDED(relay_open_plugin(&g_usb_ctrl_srv))) {
            (void)serviceDispatchIn(&g_usb_ctrl_srv, S2_RELAY_CMD_SET_USB_PAUSE, val);
        } else {
            memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
        }
    }
    mutexUnlock(&g_usb_ctrl_lock);
}

void s2HblH264Stop(void) {
    if (!g_hbl_thr_started) return;
    s2HblH264SetUsbPause(false);
    atomic_store(&g_hbl_running, false);
    threadWaitForExit(&g_hbl_thr);
    threadClose(&g_hbl_thr);
    g_hbl_thr_started = false;
    mutexLock(&g_usb_ctrl_lock);
    if (serviceIsActive(&g_usb_ctrl_srv)) {
        serviceClose(&g_usb_ctrl_srv);
        memset(&g_usb_ctrl_srv, 0, sizeof(g_usb_ctrl_srv));
    }
    mutexUnlock(&g_usb_ctrl_lock);
    if (serviceIsActive(&g_relay_srv)) {
        serviceClose(&g_relay_srv);
        memset(&g_relay_srv, 0, sizeof(g_relay_srv));
    }
    close_raw(&g_fs_root_h);
    close_raw(&g_sm_proxy_h);
}
