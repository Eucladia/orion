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
  if (a.count == 0 || b.count == 0) {
    // Both are empty strings in this case
    return 1;
  }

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

INTERNAL b32 string8_contains(String8 string, String8 search) {
  // Empty string is always valid
  if (search.count == 0) {
    return 1;
  } else if (search.count > string.count) {
    return 0;
  }

  b32 found = 0;

  for (usize i = 0; i + search.count <= string.count; i++) {
    if (string.ptr[i] != search.ptr[0]) {

      continue;
    }

    if (MEMORY_COMPARE(&string.ptr[i + 1], &search.ptr[1], search.count - 1) == 0) {
      found = 1;
      break;
    }
  }

  return found;
}

INTERNAL String8 string8_substring(String8 string, RangeUsize range) {
  String8 res = { 0 };

  if (range.min < range.max && range.max <= string.count) {
    res.ptr   = &string.ptr[range.min];
    res.count = RANGE_COUNT(range);
  }

  return res;
}

INTERNAL void string8_list_pushf(Arena *arena, String8List *list, const char *fmt, ...) {
  va_list args;
  va_start(args, fmt);

  String8 string = string8_format_v(arena, fmt, args);

  va_end(args);

  string8_list_push(arena, list, string);
}

INTERNAL void string8_list_push(Arena *arena, String8List *list, String8 string) {
  String8Node *node = PUSH_STRUCT_NO_ZERO(arena, String8Node);
  node->string      = string;

  SLL_QUEUE_PUSH(list->first, list->last, node);

  list->node_count++;
  list->total_size += string.count;
}

INTERNAL String8 string8_list_join(Arena *arena, String8List *list, String8 separator) {
  usize sep_count    = list->node_count ? (list->node_count - 1) * separator.count : 0;
  usize joined_count = list->total_size + sep_count;
  // Add another byte for convenient null termination
  u8 *buffer    = PUSH_ARRAY_NO_ZERO(arena, u8, joined_count + 1);
  u8 *write_ptr = buffer;

  for (String8Node *node = list->first; node; node = node->next) {
    if (node->string.count) {
      MEMORY_COPY(write_ptr, node->string.ptr, node->string.count);
      write_ptr += node->string.count;
    }

    if (separator.count && node->next) {
      MEMORY_COPY(write_ptr, separator.ptr, separator.count);
      write_ptr += separator.count;
    }
  }

  buffer[joined_count] = '\0';

  String8 res = { 0 };
  res.ptr     = buffer;
  res.count   = joined_count;

  return res;
}
