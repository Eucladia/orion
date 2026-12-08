#ifndef CORE_STRING_H
#define CORE_STRING_H

#include <stdio.h>
#include <stdarg.h>

// A slice of bytes.
typedef struct String8 Pod;

typedef struct String8 String8;
struct String8 {
  u8 *ptr;
  usize count;
};

#define STRING8_LITERAL(string) ((String8){ .ptr = (u8 *)(string), .count = sizeof(string "") - 1 })
#define STRING8_LITERAL_INIT(string) { .ptr = (u8 *)(string), .count = sizeof(string "") - 1 }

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

// Copies the underlying bytes in a string, additionally null terminating it
INTERNAL String8 string8_copy(Arena *arena, String8 string);
INTERNAL String8 string8_format_v(Arena *arena, const char *format, va_list args);
INTERNAL String8 string8_format(Arena *arena, const char *format, ...);

INTERNAL b32 string8_equal(String8 a, String8 b);
INTERNAL b32 string8_equal_case_insensitive(String8 a, String8 b);

#endif
