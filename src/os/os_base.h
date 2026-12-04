#ifndef OS_BASE_H
#define OS_BASE_H

typedef struct SystemInfo SystemInfo;
struct SystemInfo {
  usize allocation_granularity;
  usize page_size;
};

typedef struct Handle Handle, File;
struct Handle {
  usize v;
};

typedef struct FileProperties FileProperties;
struct FileProperties {
  usize byte_count;
};

typedef u32 FileFlags;
enum {
  FileFlags_Read    = 1 << 0,
  FileFlags_Write   = 1 << 1,
  FileFlags_Execute = 1 << 2,
  FileFlags_Search  = 1 << 3,
};

// ----- Memory Allocation

INTERNAL void *os_reserve_memory(usize size);
INTERNAL b32 os_commit_memory(void *pointer, usize size);
INTERNAL void os_decommit_memory(void *pointer, usize size);
INTERNAL void os_release_memory(void *pointer, usize size);

// ----- System

INTERNAL SystemInfo *os_system_info(void);
INTERNAL void os_exit(i32 exit_code);

// ----- File IO

INTERNAL b32 os_file_handle_is_valid(Handle handle);

INTERNAL File os_file_open(String8 path, FileFlags flags);
INTERNAL void os_file_close(File handle);
INTERNAL FileProperties os_file_properties(File handle);

INTERNAL String8 os_file_read_from_path(Arena *arena, String8 path);
INTERNAL String8 os_file_read(Arena *arena, File handle);
INTERNAL usize os_file_read_range64(File handle, RangeUsize range, void *dest);

#endif
