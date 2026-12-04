#ifndef CORE_STRING_H
#define CORE_STRING_H

// A slice of bytes.
typedef struct String8 Pod;

typedef struct String8 String8;
struct String8 {
  u8 *ptr;
  usize count;
};

#define STRING8_LITERAL(string) ((String8){ .ptr = (u8 *)(string), .count = sizeof(string) - 1 })

// Copies the underlying bytes in a string, additionally null terminating it
INTERNAL String8 string8_copy(Arena *arena, String8 string);

#endif
