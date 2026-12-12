// ----- Headers
#include "core/core_include.h"
#include "os/os_include.h"
#include "orion/i8085_include.h"
// -----  Definitions
DIAGNOSTIC_PUSH()
DIAGNOSTIC_IGNORE_UNUSED_FUNCTIONS()
#include "core/core_include.c"
#include "os/os_include.c"
#include "orion/i8085_include.c"
DIAGNOSTIC_POP()

#include <stdio.h>

typedef struct Node Node;
struct Node {
  Node *next;
  u32 value;
};

typedef struct List List;
struct List {
  Node *head;
  Node *last;
};

INTERNAL void main_thread_entry_point(int argc, char **argv) {
  u64 blah  = MIB(10);
  u32 num   = 5000;
  u64 hash  = HASH64_DATA(&num, sizeof(num));
  u64 lol   = HASH64_DATA_IDENTITY(num);
  void *mem = os_memory_reserve(4096);
  u64 a_    = HASH64_DATA_S(NULL, 0, 0);

  List list = { 0 };

  printf("list is null %d\n", list.head == NULL);

  Node a = (Node){ .next = NULL, .value = 1 };
  Node b = (Node){ .next = NULL, .value = 2 };

  SLL_QUEUE_PUSH_FRONT(list.head, list.last, &a);
  SLL_QUEUE_PUSH_FRONT(list.head, list.last, &b);

  printf(
    "blah = %llu, hash = %llu, identity hash = %llu, sizeof = %lu, top = %d, last = %d\n", blah,
    hash, lol, sizeof(num), list.head->value, list.last->value
  );

  printf("is debug? %d, std version? %ld\n", BUILD_DEBUG, __STDC_VERSION__);

  Arena *arena = ARENA_ALLOC();

  String8 add_two_bytes
    = os_file_read_from_path(arena, STRING8_LIT("./test_files/add_two_bytes.asm"));
  String8 fake_file = os_file_read_from_path(arena, STRING8_LIT(""));

  printf(
    "\nreading add_two_bytes.asm file:\n%.*s\n\nempty file:\n%.*s", (int)add_two_bytes.count,
    add_two_bytes.ptr, (int)fake_file.count, fake_file.ptr
  );

  arena_release(arena);
}
