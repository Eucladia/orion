#ifndef CORE_BASE_H
#define CORE_BASE_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdio.h>
#include <stdarg.h>

// ----- Keywords

#define GLOBAL        static
#define LOCAL_PERSIST static
#define INTERNAL      static

// ----- Common Aliases

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

typedef int8_t i8;
typedef int16_t i16;
typedef int32_t i32;
typedef int64_t i64;

// NOTE: Bit size isn't guaranteed, portable floats seem to exist in C23 though
typedef float f32;
typedef double f64;

typedef u8 b8;
typedef u16 b16;
typedef u32 b32;
typedef u64 b64;

typedef size_t usize;
// NOTE: No standard portable equivalent for signed pointer-width integers?
typedef ptrdiff_t isize;

// ----- Types

typedef struct RangeUsize RangeUsize;
struct RangeUsize {
  usize min;
  usize max;
};

// ----- Number shenanigans

#define KIB(n) (((u64)(n)) << 10)
#define MIB(n) (((u64)(n)) << 20)
#define GIB(n) (((u64)(n)) << 30)
#define TIB(n) (((u64)(n)) << 40)

#define THOUSAND(n) (((u64)(n) * 1000))
#define MILLION(n)  (((u64)(n) * 1000000))
#define BILLION(n)  (((u64)(n) * 1000000000))

#define MIN(a, b) ((a) < (b) ? (a) : (b))
#define MAX(a, b) ((a) > (b) ? (a) : (b))

#define CLAMP_TOP(value, upper)    MIN(value, upper)
#define CLAMP_BOTTOM(lower, value) MAX(lower, value)
#define CLAMP(value, lower, upper) MIN((upper), MAX((lower), (value)))

#define ALIGN_UP(x, align)        (((x) + ((align) - 1)) - (((x) + ((align) - 1)) % (align)))
#define ALIGN_DOWN(x, align)      ((x) - ((x) % (align)))
#define POW2_ALIGN_UP(x, align)   (((x) + ((align) - 1)) & (~((align) - 1)))
#define POW2_ALIGN_DOWN(x, align) ((x) & (~((align) - 1)))

#define IS_POW_2(x)        ((x) != 0 && ((x) & ((x) - 1)) == 0)
#define IS_ZERO_OR_POW2(x) ((x) == 0 || ((x) & ((x) - 1)) == 0)

// ----- Linked list helpers

// A singly-linked list with the head pointer, functionally a stack
#define SLL_STACK_PUSH_N(head, node, next_field) \
  do {                                           \
    (node)->next_field = (head);                 \
    (head)             = (node);                 \
  } while (0)

#define SLL_STACK_POP_N(head, next_field) \
  do {                                    \
    (head) = (head)->next_field;          \
  } while (0)

// A singly-linked list with a head and last pointer, functionally a queue
#define SLL_QUEUE_PUSH_N(head, last, node, next_field) \
  do {                                                 \
    if ((last)) {                                      \
      (last)->next_field = (node);                     \
      (last)             = (node);                     \
    } else {                                           \
      (head) = (node);                                 \
      (last) = (node);                                 \
    }                                                  \
    (node)->next_field = NULL;                         \
  } while (0)

#define SLL_QUEUE_PUSH_FRONT_N(head, last, node, next_field) \
  do {                                                       \
    (node)->next_field = (head);                             \
    (head)             = (node);                             \
    if ((last) == NULL) {                                    \
      (last) = (node);                                       \
    }                                                        \
  } while (0)

#define SLL_QUEUE_POP_N(head, last, next_field) \
  do {                                          \
    if ((head) == (last)) {                     \
      (head) = NULL;                            \
      (last) = NULL;                            \
    } else {                                    \
      (head) = (head)->next_field;              \
    }                                           \
  } while (0)

// A doubly-linked list with a head and last pointer
#define DLL_PUSH_FRONT_NP(head, last, node, next_field, prev_field) \
  do {                                                              \
    (node)->next_field = (head);                                    \
    (node)->prev_field = NULL;                                      \
    if ((head) == NULL) {                                           \
      (last) = (node);                                              \
    } else {                                                        \
      (head)->prev_field = (node);                                  \
    }                                                               \
    (head) = (node);                                                \
  } while (0)

#define DLL_PUSH_BACK_NP(head, last, node, next_field, prev_field) \
  do {                                                             \
    (node)->next_field = NULL;                                     \
    (node)->prev_field = (last);                                   \
    if ((last) == NULL) {                                          \
      (head) = (node);                                             \
    } else {                                                       \
      (last)->next_field = (node);                                 \
    }                                                              \
    (last) = (node);                                               \
  } while (0)

#define DLL_INSERT_NP(head, last, node, prev_node, next_field, prev_field) \
  do {                                                                     \
    if ((prev_node) == NULL) {                                             \
      DLL_PUSH_FRONT_NP(head, last, node, next_field, prev_field)          \
    } else if ((prev_node)->next_field == NULL) {                          \
      DLL_PUSH_BACK_NP(head, last, node, next_field, prev_field)           \
    } else {                                                               \
      (prev_node)->next_field->prev_field = (node);                        \
      (node)->next_field                  = (prev_node)->next_field;       \
      (node)->prev_field                  = (prev_node);                   \
      (prev_node)->next_field             = (node);                        \
    }                                                                      \
  } while (0)

#define DLL_POP_FRONT_NP(head, last, next_field, prev_field) \
  do {                                                       \
    if ((head) == (last)) {                                  \
      (head) = NULL;                                         \
      (last) = NULL;                                         \
    } else {                                                 \
      (head)             = (head)->next_field;               \
      (head)->prev_field = NULL;                             \
    }                                                        \
  } while (0)

#define DLL_POP_BACK_NP(head, last, next_field, prev_field) \
  do {                                                      \
    if ((head) == (last)) {                                 \
      (head) = NULL;                                        \
      (last) = NULL;                                        \
    } else {                                                \
      (last)             = (last)->prev_field;              \
      (last)->next_field = NULL;                            \
    }                                                       \
  } while (0)

#define DLL_REMOVE_NP(head, last, node, next_field, prev_field) \
  do {                                                          \
    if ((node)->prev_field) {                                   \
      (node)->prev_field->next_field = (node)->next_field;      \
    } else {                                                    \
      (head) = (node)->next_field;                              \
    }                                                           \
    if ((node)->next_field) {                                   \
      (node)->next_field->prev_field = (node)->prev_field;      \
    } else {                                                    \
      (last) = (node)->prev_field;                              \
    }                                                           \
    (node)->next_field = NULL;                                  \
    (node)->prev_field = NULL;                                  \
  } while (0)

// Convenience helpers

#define SLL_STACK_PUSH(head, node) SLL_STACK_PUSH_N(head, node, next)
#define SLL_STACK_POP(head)        SLL_STACK_POP_N(head, next)

#define SLL_QUEUE_PUSH(head, last, node)       SLL_QUEUE_PUSH_N(head, last, node, next)
#define SLL_QUEUE_PUSH_FRONT(head, last, node) SLL_QUEUE_PUSH_FRONT_N(head, last, node, next)
#define SLL_QUEUE_POP(head, last)              SLL_QUEUE_POP_N(head, last, next)

#define DLL_PUSH_FRONT(head, last, node) DLL_PUSH_FRONT_NP(head, last, node, next, prev)
#define DLL_PUSH_BACK(head, last, node)  DLL_PUSH_BACK_NP(head, last, node, next, prev)
#define DLL_INSERT(head, last, node, prev_node) \
  DLL_INSERT_NP(head, last, node, prev_node, next, prev)
#define DLL_POP_FRONT(head, last)    DLL_POP_FRONT_NP(head, last, next, prev)
#define DLL_POP_BACK(head, last)     DLL_POP_BACK_NP(head, last, next, prev)
#define DLL_REMOVE(head, last, node) DLL_REMOVE_NP(head, last, node, next, prev)

// ----- Convenience Macros

#define RANGE(kind, from, to) ((CONCAT_TOKENS(Range, kind)){ .min = from, .max = to })
#define RANGE_COUNT(range)    ((range).max - (range).min)
#define RANGE_EQUAL(r1, r2)   ((r1).min == (r2).min && (r1).max == (r2).max)
#define ARRAY_COUNT(array)    (sizeof(array) / sizeof((array)[0]))

#define MEMORY_ZERO(base_ptr, size)           memset((base_ptr), 0, (size))
#define MEMORY_COPY(dest, src, size)          memmove((dest), (src), (size))
#define MEMORY_COPY_NO_ALIAS(dest, src, size) memcpy((dest), (src), (size))
#define MEMORY_COMPARE(a, b, size)            memcmp((a), (b), (size))

#define STATIC_ASSERT(cond, ident, msg) typedef u8 CONCAT_TOKENS(ident, __LINE__)[(cond) ? 1 : -1]

#define BITSET_HAS_FLAG(bitset, flag)     (((bitset) & (flag)) == (flag))
#define BITSET_HAS_ANY_FLAG(bitset, flag) (((bitset) & (flag)) != 0)
#define BITSET_ADD_FLAG(bitset, flag)     ((bitset) | (flag))
#define BITSET_REMOVE_FLAG(bitset, flag)  ((bitset) & ~(flag))

#define FOR_EACH_INDEX(T, var, count)         for (T var = 0; var < (count); var++)
#define FOR_EACH_INDEX_REVERSE(T, var, count) for (T var = (count); var-- > 0;)

#define ASSERT_ALWAYS(x) \
  do {                   \
    if (!(x)) {          \
      TRAP();            \
    }                    \
  } while (0)

#define UNUSED(x) (void)(x)

#if BUILD_DEBUG
  #define ASSERT(x) ASSERT_ALWAYS(x)
#else
  #define ASSERT(x) UNUSED(x)
#endif

// ----- Macro helpers
#define STRINGIFY_VALUE(a) STRINGIFY_IMPL(a)
#define STRINGIFY(a)       #a

#define CONCAT_TOKENS(a, b) CONCAT_GLUE(a, b)
#define CONCAT_GLUE(a, b)   a##b

#endif
