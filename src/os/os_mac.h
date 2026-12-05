#ifndef OS_MAC_H
#define OS_MAC_H

#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/errno.h>

#include <fcntl.h>
#include <stdlib.h>
#include <unistd.h>
#include <limits.h>

typedef struct MacOS_State MacOS_State;
struct MacOS_State {
  OS_SystemInfo system_info;
};

GLOBAL MacOS_State MACOS_STATE = { 0 };

#define MACOS_HANDLE_PACK(fd)   ((usize)(fd) + 1)
#define MACOS_HANDLE_UNPACK(fd) ((fd) - 1)

#endif
