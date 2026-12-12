// ----- OS Memory

INTERNAL void *os_memory_reserve(usize size) {
  void *res = mmap(NULL, size, PROT_NONE, MAP_ANON | MAP_PRIVATE, -1, 0);

  if (res == MAP_FAILED) {
    return NULL;
  }

  return res;
}

INTERNAL b32 os_memory_commit(void *pointer, usize size) {
  mprotect(pointer, size, PROT_READ | PROT_WRITE);

  return 1;
}

INTERNAL b32 os_memory_decommit(void *pointer, usize size) {
  void *res = mmap(NULL, size, PROT_NONE, MAP_ANON | MAP_PRIVATE | MAP_FIXED, -1, 0);

  return res == pointer;
}

INTERNAL void os_memory_release(void *pointer, usize size) {
  munmap(pointer, size);
}

INTERNAL OS_SystemInfo *os_system_info(void) {
  return &MACOS_STATE.system_info;
}

INTERNAL void os_exit(i32 exit_code) {
  exit(exit_code);
}

// ----- File IO

INTERNAL b32 os_file_handle_is_valid(OS_Handle handle) {
  // NOTE: The handle with value 0 is valid on posix, and it represents stdin, so a valid
  // internal handle is shifted up 1. This works fine since file descriptors can't
  // exceed INT32_MAX.
  return handle.v != 0;
}

INTERNAL OS_File os_file_open(String8 path, OS_FileFlags flags) {
  int final_flags = 0;

  if (BITSET_HAS_FLAG(flags, OS_FileFlags_Read | OS_FileFlags_Write)) {
    final_flags = BITSET_ADD_FLAG(final_flags, O_RDWR);
  } else if (BITSET_HAS_FLAG(flags, OS_FileFlags_Read)) {
    final_flags = BITSET_ADD_FLAG(final_flags, O_RDONLY);
  } else if (BITSET_HAS_FLAG(flags, OS_FileFlags_Write)) {
    final_flags = BITSET_ADD_FLAG(final_flags, O_WRONLY);
  } else if (BITSET_HAS_FLAG(flags, OS_FileFlags_Execute)) {
    final_flags = BITSET_ADD_FLAG(final_flags, O_EXEC);
  } else if (BITSET_HAS_FLAG(flags, OS_FileFlags_Search)) {
    final_flags = BITSET_ADD_FLAG(final_flags, O_SEARCH);
  }

  TempArena scratch = SCRATCH_BEGIN(NULL, 0);

  String8 c_string = string8_copy(scratch.arena, path);

  int fd = open((char *)c_string.ptr, final_flags);

  SCRATCH_END(scratch);

  OS_File file = { 0 };

  if (fd != -1) {
    file.v = MACOS_HANDLE_PACK(fd);
  }

  return file;
}

INTERNAL void os_file_close(OS_File handle) {
  if (os_file_handle_is_valid(handle)) {
    close(MACOS_HANDLE_UNPACK(handle.v));
  }
}

INTERNAL OS_FileProperties os_file_properties(OS_File handle) {
  OS_FileProperties props = { 0 };

  if (os_file_handle_is_valid(handle)) {
    struct stat data = { 0 };

    int fstat_res = fstat(MACOS_HANDLE_UNPACK(handle.v), &data);

    if (fstat_res != -1) {
      props.byte_count = data.st_size;
    }
  }

  return props;
}

INTERNAL String8 os_file_read_from_path(Arena *arena, String8 path) {
  OS_File handle = os_file_open(path, OS_FileFlags_Read);
  String8 data   = os_file_read(arena, handle);

  os_file_close(handle);

  return data;
}

INTERNAL String8 os_file_read(Arena *arena, OS_File handle) {
  usize file_size = os_file_properties(handle).byte_count;
  String8 string  = { 0 };

  if (os_file_handle_is_valid(handle) && file_size != 0) {
    RangeUsize range    = RANGE(Usize, 0, file_size);
    u8 *buffer          = PUSH_ARRAY_NO_ZERO(arena, u8, file_size);
    usize bytes_written = os_file_read_range64(handle, range, buffer);

    string.ptr   = buffer;
    string.count = bytes_written;
  }

  return string;
}

INTERNAL usize os_file_read_range64(OS_File handle, RangeUsize range, void *dest) {
  usize bytes_read = 0;

  if (os_file_handle_is_valid(handle)) {
    usize fd            = MACOS_HANDLE_UNPACK(handle.v);
    usize bytes_to_read = RANGE_COUNT(range);

    while (bytes_to_read > 0) {
      u8 *curr_dest = (u8 *)dest + bytes_read;
      usize offset  = range.min + bytes_read;
      // NOTE: `pread` on macOS can fail if the bytes to read is > 2 GB.
      usize bytes_to_read_clamped = MIN(bytes_to_read, INT_MAX);
      isize pread_res             = pread(fd, curr_dest, bytes_to_read_clamped, offset);

      if (pread_res == -1) {
        if (errno == EINTR) {
          continue;
        }

        break;
      }

      bytes_to_read -= pread_res;
      bytes_read += pread_res;

      if (pread_res == 0) {
        break;
      }
    }
  }

  return bytes_read;
}

// ----- OS specific entry point

int main(int argc, char **argv) {
  // TODO: EXCEPTION HANDLER

  // Extract system info
  {
    usize page_size = (usize)sysconf(_SC_PAGE_SIZE);

    MACOS_STATE.system_info.page_size              = page_size;
    MACOS_STATE.system_info.allocation_granularity = page_size;
  }

  // Setup TLS
  {
    ThreadContext *thread_ctx = thread_ctx_alloc();
    thread_ctx_select(thread_ctx);
  }

  // Call into program entry point
  main_thread_entry_point(argc, argv);

  return 0;
}
