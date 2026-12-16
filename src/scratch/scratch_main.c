// ----- Headers
#include "core/core_include.h"
#include "os/os_include.h"
#include "orion/i8085_include.h"
#include "tests/core_test.h"
// -----  Definitions
DIAGNOSTIC_PUSH()
DIAGNOSTIC_IGNORE_UNUSED_FUNCTIONS()
#include "core/core_include.c"
#include "os/os_include.c"
#include "orion/i8085_include.c"
#include "tests/core_test.c"
DIAGNOSTIC_POP()

INTERNAL void main_thread_entry_point(int argc, char **argv) {
  String8 string   = STRING8_LIT("abc");
  String8 pat      = STRING8_LIT("a");
  usize index      = string8_index_of(string, pat);
  b32 contains     = string8_contains(string, pat);
  b32 starts       = string8_starts_with(string, pat);
  b32 empty_string = string8_starts_with(STRING8_LIT(""), STRING8_LIT("--"));

  printf(
    "index: %zu, contains: %d, starts: %d, empty: %d\n", index, contains, starts, empty_string
  );
}
