#ifndef OS_BASE_H
#define OS_BASE_H

typedef struct OS_SystemInfo OS_SystemInfo;
struct OS_SystemInfo {
  usize allocation_granularity;
  usize page_size;
};

typedef struct OS_Handle OS_Handle, OS_File;
struct OS_Handle {
  usize v;
};

typedef struct OS_FileProperties OS_FileProperties;
struct OS_FileProperties {
  usize byte_count;
};

typedef u32 OS_FileFlags;
enum {
  OS_FileFlags_Read    = 1 << 0,
  OS_FileFlags_Write   = 1 << 1,
  OS_FileFlags_Execute = 1 << 2,
  OS_FileFlags_Search  = 1 << 3,
};

// ----- Memory Allocation

INTERNAL void *os_reserve_memory(usize size);
INTERNAL b32 os_commit_memory(void *pointer, usize size);
INTERNAL void os_decommit_memory(void *pointer, usize size);
INTERNAL void os_release_memory(void *pointer, usize size);

// ----- System

INTERNAL OS_SystemInfo *os_system_info(void);
INTERNAL void os_exit(i32 exit_code);

// ----- File IO

INTERNAL b32 os_file_handle_is_valid(OS_Handle handle);

INTERNAL OS_File os_file_open(String8 path, OS_FileFlags flags);
INTERNAL void os_file_close(OS_File handle);
INTERNAL OS_FileProperties os_file_properties(OS_File handle);

INTERNAL String8 os_file_read_from_path(Arena *arena, String8 path);
INTERNAL String8 os_file_read(Arena *arena, OS_File handle);
INTERNAL usize os_file_read_range64(OS_File handle, RangeUsize range, void *dest);

#endif
