#ifndef CORE_COMPILER
#define CORE_COMPILER

// ----- Common compiler stuff

#if COMPILER_MSVC
  #define TRAP() __debugbreak()
#elif COMPILER_CLANG || COMPILER_GCC
  #define TRAP() __builtin_trap()
#else
  #error "`Trap` intrinsic not found for this compiler"
#endif

#if COMPILER_MSVC || COMPILER_CLANG
  #define ALIGN_OF(T) __alignof(T)
#elif COMPILER_GCC
  #define ALIGN_OF(T) __alignof__(T)
#else
  #error "`alignof` not found for this compiler"
#endif

#if COMPILER_CLANG
  #define EXPECT(expr, val) __builtin_expect((expr), (val))
#else
  #define EXPECT(expr, val) (expr)
#endif

#define LIKELY(expr)   EXPECT(expr, 1)
#define UNLIKELY(expr) EXPECT(expr, 0)

#if COMPILER_MSVC
  #define THREAD_LOCAL __declspec(thread)
#elif COMPILER_CLANG || COMPILER_GCC
  #define THREAD_LOCAL __thread
#else
  #error "`Thread locals` not found for this compiler"
#endif

#if COMPILER_MSVC
  #define ALWAYS_INLINE __forceinline
#elif COMPILER_CLANG || COMPILER_GCC
  #define ALWAYS_INLINE __attribute__((always_inline))
#else
  #error "`Always inline` not found for this compiler"
#endif

#if COMPILER_MSVC
  #define NO_INLINE __declspec(noinline)
#elif COMPILER_CLANG || COMPILER_GCC
  #define NO_INLINE __attribute__((noinline))
#else
  #error "`No inline` not found for this compiler"
#endif

#define COMPILER_PRAGMA(x) _Pragma(#x)

#if COMPILER_CLANG || COMPILER_GCC
  #define DIAGNOSTIC_PUSH()                    _Pragma("GCC diagnostic push")
  #define DIAGNOSTIC_POP()                     _Pragma("GCC diagnostic pop")
  #define DIAGNOSTIC_IGNORE(FLAG)              COMPILER_PRAGMA(GCC diagnostic ignored FLAG)
  #define DIAGNOSTIC_IGNORE_UNUSED_FUNCTIONS() DIAGNOSTIC_IGNORE("-Wunused-function")
#else
  #define DIAGNOSTIC_PUSH()
  #define DIAGNOSTIC_POP()
  #define DIAGNOSTIC_IGNORE(FLAG)
  #define DIAGNOSTIC_IGNORE_UNUSED_FUNCTIONS()
#endif

#endif
