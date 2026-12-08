// ----- Character functions

INTERNAL b32 char_is_ascii(u8 character) {
  return character <= 127;
}

INTERNAL b32 char_is_numeric(u8 character) {
  return character >= '0' && character <= '9';
}

INTERNAL b32 char_is_alphabetic(u8 character) {
  return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z');
}

INTERNAL b32 char_is_alphanumeric(u8 character) {
  return char_is_numeric(character) || char_is_alphabetic(character);
}

INTERNAL b32 char_is_linebreak(u8 character) {
  return character == '\n' || character == '\r';
}

INTERNAL b32 char_is_horizontal_whitespace(u8 character) {
  return character == ' ' || character == '\t' || character == '\x0C';
}

INTERNAL b32 char_is_whitespace(u8 character) {
  return char_is_linebreak(character) || char_is_horizontal_whitespace(character);
}

INTERNAL u8 char_to_ascii_uppercase(u8 character) {
  u8 res = character;

  if (character >= 'a' && character <= 'z') {
    res = character & ~(1 << 5);
  }

  return res;
}

INTERNAL u8 char_to_ascii_lowercase(u8 character) {
  u8 res = character;

  if (character >= 'A' && character <= 'Z') {
    res = character | (1 << 5);
  }

  return res;
}

INTERNAL b32 char_equal_case_insensitive(u8 a, u8 b) {
  return char_to_ascii_lowercase(a) == char_to_ascii_lowercase(b);
}

// ----- String functions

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

INTERNAL String8 string8_format_v(Arena *arena, const char *format, va_list args) {
  String8 res = { 0 };
  va_list args_copy;

  va_copy(args_copy, args);

  int space_needed = vsnprintf(NULL, 0, format, args_copy);

  if (space_needed > 0) {
    // +1 since vsnprintf null terminates, so only N-1 bytes get written
    usize bytes_needed = space_needed + 1;
    void *buffer       = PUSH_ARRAY_NO_ZERO(arena, u8, bytes_needed);

    vsnprintf(buffer, bytes_needed, format, args);

    res.ptr   = buffer;
    res.count = space_needed;
  }

  va_end(args_copy);

  return res;
}

INTERNAL String8 string8_format(Arena *arena, const char *format, ...) {
  va_list args;

  va_start(args, format);
  String8 result = string8_format_v(arena, format, args);
  va_end(args);

  return result;
}

INTERNAL b32 string8_equal(String8 a, String8 b) {
  if (a.count != b.count) {
    return 0;
  }

  // NOTE: Calling `memcmp` with a NULL pointer is UB, even if the bytes to compare is 0,
  // so we need to do some kind of null check before
  return a.ptr == b.ptr || MEMORY_COMPARE(a.ptr, b.ptr, a.count) == 0;
}

INTERNAL b32 string8_equal_case_insensitive(String8 a, String8 b) {
  if (a.count != b.count) {
    return 0;
  }

  for (usize i = 0; i < a.count; i++) {
    u8 a_char = a.ptr[i];
    u8 b_char = b.ptr[i];

    if (!char_equal_case_insensitive(a_char, b_char)) {
      return 0;
    }
  }

  return 1;
}
