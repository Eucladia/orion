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

INTERNAL String8 string8_substring(String8 string, RangeUsize range) {
  String8 res = { 0 };

  if (range.min < range.max && range.max <= string.count) {
    res.ptr   = &string.ptr[range.min];
    res.count = RANGE_COUNT(range);
  }

  return res;
}

INTERNAL String8 string8_from_c_string(char *string) {
  String8 res = { 0 };
  res.ptr     = (u8 *)string;
  res.count   = strlen(string);

  return res;
}

INTERNAL usize string8_index_of(String8 string, String8 search) {
  if (search.count == 0) {
    return 0;
  }

  usize index = string.count;

  if (string.count >= search.count) {
    for (usize i = 0; i <= string.count - search.count; i++) {
      if (string.ptr[i] != search.ptr[0]) {
        continue;
      }

      if (
        search.count == 1
        || MEMORY_COMPARE(&string.ptr[i + 1], &search.ptr[1], search.count - 1) == 0
      ) {
        index = i;
        break;
      }
    }
  }

  return index;
}

INTERNAL b32 string8_equal(String8 a, String8 b) {
  if (a.count != b.count) {
    return 0;
  }

  // NOTE: Calling `memcmp` with a NULL pointer is UB, even if the bytes to compare is 0,
  if (a.count == 0 || b.count == 0) {
    // Both strings can only be empty in this case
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
  // Empty search string is always valid
  if (search.count == 0) {
    return 1;
  }

  usize index = string8_index_of(string, search);

  return index < string.count;
}

INTERNAL b32 string8_starts_with(String8 string, String8 prefix) {
  if (prefix.count > string.count) {
    return 0;
  }

  String8 prefix_substring = string8_substring(string, RANGE(Usize, 0, prefix.count));

  return string8_equal(prefix_substring, prefix);
}

INTERNAL void string8_list_pushf(Arena *arena, String8List *list, const char *fmt, ...) {
  va_list args;
  va_start(args, fmt);

  String8 string = string8_format_v(arena, fmt, args);

  va_end(args);

  string8_list_push(arena, list, string);
}

INTERNAL void string8_list_push_node(String8List *list, String8Node *node) {
  SLL_QUEUE_PUSH(list->first, list->last, node);

  list->node_count++;
  list->total_size += node->string.count;
}

INTERNAL void string8_list_push(Arena *arena, String8List *list, String8 string) {
  String8Node *node = PUSH_STRUCT_NO_ZERO(arena, String8Node);
  node->string      = string;

  string8_list_push_node(list, node);
}

INTERNAL String8 string8_list_join(Arena *arena, String8List *list, String8 separator) {
  StringJoinParams join_opts = { .separator = separator };
  String8 res                = string8_list_join_ex(arena, list, join_opts);

  return res;
}

INTERNAL String8
string8_list_join_ex(Arena *arena, String8List *list, StringJoinParams join_params) {
  usize pre_count = join_params.per_node_prefix.count;
  usize suf_count = join_params.per_node_suffix.count;
  usize sep_count = join_params.separator.count;

  usize pre_space_needed = pre_count * list->node_count;
  usize suf_space_needed = suf_count * list->node_count;
  usize sep_space_needed = list->node_count ? (list->node_count - 1) * sep_count : 0;
  usize joined_count = pre_space_needed + list->total_size + sep_space_needed + suf_space_needed;

  String8 res = { 0 };
  // Add another byte for convenient null termination
  res.ptr   = PUSH_ARRAY_NO_ZERO(arena, u8, joined_count + 1);
  res.count = joined_count;

  u8 *write_ptr = res.ptr;

  for (String8Node *node = list->first; node; node = node->next) {
    if (pre_count) {
      MEMORY_COPY(write_ptr, join_params.per_node_prefix.ptr, pre_count);
      write_ptr += pre_count;
    }

    if (node->string.count) {
      MEMORY_COPY(write_ptr, node->string.ptr, node->string.count);
      write_ptr += node->string.count;
    }

    if (suf_count) {
      MEMORY_COPY(write_ptr, join_params.per_node_suffix.ptr, suf_count);
      write_ptr += suf_count;
    }

    if (sep_count && node->next) {
      MEMORY_COPY(write_ptr, join_params.separator.ptr, sep_count);
      write_ptr += sep_count;
    }
  }

  res.ptr[res.count] = '\0';

  return res;
}

INTERNAL String8List
string8_split_by_char(Arena *arena, String8 input, u8 separator, StringSplitFlags flags) {
  String8List splits = { 0 };
  usize split_start  = 0;

  for (usize i = 0; i < input.count; i++) {
    u8 byte = input.ptr[i];

    if (byte == separator) {
      String8 slice = string8_substring(input, RANGE(Usize, split_start, i));

      if (BITSET_HAS_FLAG(flags, StringSplitFlags_KeepEmpties) || slice.count) {
        string8_list_push(arena, &splits, slice);
      }

      split_start = i + 1;
    }
  }

  // Push the last split, if any
  if (input.count) {
    String8 slice = string8_substring(input, RANGE(Usize, split_start, input.count));

    if (BITSET_HAS_FLAG(flags, StringSplitFlags_KeepEmpties) || slice.count) {
      string8_list_push(arena, &splits, slice);
    }
  }

  return splits;
}

INTERNAL void string8_list_concat_in_place(String8List *dst, String8List *src) {
  if (src->first) {
    if (dst->first) {
      dst->last->next = src->first;
    } else {
      dst->first = src->first;
    }

    dst->last = src->last;

    dst->node_count += src->node_count;
    dst->total_size += src->total_size;
  }

  // Zero out the source
  *src = (String8List){ 0 };
}

INTERNAL String8List
string8_list_from_string8_array(Arena *arena, String8 *strings, usize strings_count) {
  String8List res = { 0 };

  if (strings_count) {
    String8Node *nodes = PUSH_ARRAY_NO_ZERO(arena, String8Node, strings_count);

    for (usize i = 0; i < strings_count; i++) {
      String8Node *node = &nodes[i];
      node->string      = strings[i];

      string8_list_push_node(&res, node);
    }
  }

  return res;
}

INTERNAL String8List
string8_list_from_c_string_array(Arena *arena, char **strings, usize strings_count) {
  String8List res = { 0 };

  if (strings_count) {
    String8Node *nodes = PUSH_ARRAY_NO_ZERO(arena, String8Node, strings_count);

    for (usize i = 0; i < strings_count; i++) {
      String8Node *node = &nodes[i];
      node->string      = string8_from_c_string(strings[i]);

      string8_list_push_node(&res, node);
    }
  }

  return res;
}
