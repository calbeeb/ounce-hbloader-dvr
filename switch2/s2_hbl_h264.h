// SPDX-License-Identifier: MIT
// Hardware NVENC H.264 (0081) + Global vi2 NV12 (0083) Streamer for ounce-hbloader (ALL .nro Homebrew & hbmenu)
// Relays 1080p60 Hardware H.264 to 003a (:9091) over kaiHEN Plugin IPC ("gsv3-vi2-poc") — zero bsd!
#pragma once

#include <switch.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Starts the background Hardware H.264 streamer thread (0 MB / 0% CPU until viewer connects to :9091). */
void s2HblH264Start(Service* hen);

/* Stops the background streamer thread cleanly and releases all 0081/vi2 resources. */
void s2HblH264Stop(void);

/* Returns the background streamer thread handle (or INVALID_HANDLE) so handleNroThreads skips it. */
Handle s2HblH264GetThreadHandle(void);

/* Registers the currently loaded NRO's borrowed GSV1/sync handle pointers (or NULL if unavailable)
 * before entering the NRO. source_tag must be a static string ("DYNSYM", "BSS_SCAN", or "GSVT_11"). */
void s2HblH264NotifyNroLoaded(const volatile Handle* gsv_srv_ptr,
                              const volatile Handle* gsv_sync_ptr,
                              const char* source_tag);

/* Aborts any active streaming session, tears down encoder/vi2 (0x3fb + 0x333), and clears borrowed
 * pointers synchronously BEFORE clean_main unmaps the NRO image. */
void s2HblH264NotifyNroExiting(void);

/* Temporarily pauses/resumes gsv3-vi2-poc's usb:ds device in memory (without touching saved INI)
 * so standalone MTP .nro tools like ounce-mtp.nro can bind usb:ds automatically. */
void s2HblH264SetUsbPause(bool pause);

#ifdef __cplusplus
}
#endif
