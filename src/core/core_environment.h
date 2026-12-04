#ifndef CORE_ENVIRONMENT_H
#define CORE_ENVIRONMENT_H

// Determine the OS
#if defined(__APPLE__) && defined(__MACH__)
  #define OS_MAC 1
#elif defined(_WIN32)
  #define OS_WINDOWS 1
#elif defined(__gnu_linux__) || defined(__linux__)
  #define OS_LINUX 1
#else
  #error "Unknown OS"
#endif

// Determine the compiler
#if defined(__clang__)
  #define COMPILER_CLANG 1
#elif defined(_MSC_VER)
  #define COMPILER_MSVC 1
#elif defined(__GNUC__) || defined(__GNUG__)
  #define COMPILER_GCC 1
#else
  #error "Unknown compiler"
#endif

#define ARCH_POINTER_SIZE sizeof(void *)

// Zero out the unset options
#if !defined(BUILD_DEBUG)
  #define BUILD_DEBUG 1
#endif

#ifndef OS_MAC
  #define OS_MAC 0
#endif
#ifndef OS_WINDOWS
  #define OS_WINDOWS 0
#endif
#ifndef OS_LINUX
  #define OS_LINUX 0
#endif

#ifndef COMPILER_CLANG
  #define COMPILER_CLANG 0
#endif
#ifndef COMPILER_MSVC
  #define COMPILER_MSVC 0
#endif
#ifndef COMPILER_GCC
  #define COMPILER_GCC 0
#endif

#endif
