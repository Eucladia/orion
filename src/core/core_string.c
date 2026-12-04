INTERNAL String8 string8_copy(Arena *arena, String8 string) {
  String8 result = { 0 };

  result.ptr   = PUSH_ARRAY_NO_ZERO(arena, u8, string.count + 1);
  result.count = string.count;

  if (string.count > 0) {
    MEMORY_COPY(result.ptr, string.ptr, string.count);
  }

  // Null terminate for convenience
  result.ptr[result.count] = '\0';

  return result;
}
