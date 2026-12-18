#ifndef CORE_STRING_H
#define CORE_STRING_H

// A slice of bytes.
typedef struct String8 Pod;

typedef struct String8 String8;
typedef struct String8Node String8Node;
typedef struct String8List String8List;

struct String8 {
  u8 *ptr;
  usize count;
};

struct String8List {
  String8Node *first;
  String8Node *last;
  usize node_count;
  usize total_size;
};

struct String8Node {
  String8Node *next;
  String8 string;
};

typedef struct StringJoinParams StringJoinParams;
struct StringJoinParams {
  String8 per_node_prefix;
  String8 separator;
  String8 per_node_suffix;
};

typedef u8 StringSplitFlags;
enum {
  StringSplitFlags_None        = 0,
  StringSplitFlags_KeepEmpties = 1 << 0,
};

#define STRING8_LIT(string)            ((String8)STRING8_LIT_INIT(string))
#define STRING8_LIT_INIT(string)       { .ptr = (u8 *)(string), .count = sizeof(string "") - 1 }
#define STRING8_FORMAT_UNPACK(string8) (int)(string8).count, (char *)(string8).ptr

#define STRING8_LIST_FROM_STRS(arena, ...)                                         \
  string8_list_from_string8_array(                                                 \
    (arena), (String8[]){ __VA_ARGS__ }, ARRAY_COUNT(((String8[]){ __VA_ARGS__ })) \
  )
#define STRING8_LIST_FROM_C_STRS(arena, ...)                                     \
  string8_list_from_c_string_array(                                              \
    (arena), (char *[]){ __VA_ARGS__ }, ARRAY_COUNT(((char *[]){ __VA_ARGS__ })) \
  )
// ----- Character functions

INTERNAL b32 char_is_ascii(u8 character);
INTERNAL b32 char_is_numeric(u8 character);
INTERNAL b32 char_is_alphabetic(u8 character);
INTERNAL b32 char_is_alphanumeric(u8 character);
INTERNAL b32 char_is_linebreak(u8 character);
INTERNAL b32 char_is_whitespace(u8 character);
INTERNAL b32 char_is_horizontal_whitespace(u8 character);

INTERNAL u8 char_to_ascii_uppercase(u8 byte);
INTERNAL u8 char_to_ascii_lowercase(u8 byte);

INTERNAL b32 char_equal_case_insensitive(u8 a, u8 b);

// ----- String functions

INTERNAL String8 string8_copy(Arena *arena, String8 string);
INTERNAL String8 string8_format_v(Arena *arena, const char *format, va_list args);
INTERNAL String8 string8_format(Arena *arena, const char *format, ...);
INTERNAL String8 string8_substring(String8 string, RangeUsize range);
INTERNAL String8 string8_from_c_string(char *string);

INTERNAL usize string8_index_of(String8 string, String8 search);

INTERNAL b32 string8_equal(String8 a, String8 b);
INTERNAL b32 string8_equal_case_insensitive(String8 a, String8 b);
INTERNAL b32 string8_contains(String8 string, String8 search);
INTERNAL b32 string8_starts_with(String8 string, String8 prefix);

// ----- String8List functions

INTERNAL void string8_list_pushf(Arena *arena, String8List *list, const char *fmt, ...);
INTERNAL void string8_list_push_node(String8List *list, String8Node *node);
INTERNAL void string8_list_push(Arena *arena, String8List *list, String8 string);

INTERNAL String8 string8_list_join(Arena *arena, String8List *list, String8 separator);
INTERNAL String8
string8_list_join_ex(Arena *arena, String8List *list, StringJoinParams join_params);

INTERNAL String8List
string8_split_by_char(Arena *arena, String8 input, u8 separator, StringSplitFlags flags);
INTERNAL void string8_list_concat_in_place(String8List *dst, String8List *src);
INTERNAL String8List
string8_list_from_string8_array(Arena *arena, String8 *strings, usize strings_count);
INTERNAL String8List
string8_list_from_c_string_array(Arena *arena, char **strings, usize strings_count);

#endif
