#ifndef CORE_ARENA_H
#define CORE_ARENA_H

#define ARENA_HEADER_SIZE 128

typedef struct Arena Arena;
struct Arena {
  // Currently allocated arena chunk
  Arena *current;
  // Previous arena chunk
  Arena *prev;
  // Cumulative offset of this arena in the arena chain
  u64 base_position;
  // Next allocation offset for this arena
  usize position;
  // The reserve amount, stored for future chunks
  usize reserve_amount;
  // The commit amount, stored for future chunks
  usize commit_amount;
  // The current amount reserved for this arena
  usize reserved;
  // The current amount committed for this arena
  usize committed;
  // Free list of arena chunks
  Arena *free_list;
};
STATIC_ASSERT(sizeof(Arena) <= ARENA_HEADER_SIZE, arena_header_check, "Arena too large");

typedef struct ArenaParams ArenaParams;
struct ArenaParams {
  usize reserve_amount;
  usize commit_amount;
};

typedef struct TempArena TempArena;
struct TempArena {
  Arena *arena;
  u64 position;
};

const GLOBAL usize ARENA_DEFAULT_RESERVE_AMOUNT = MIB(64);
const GLOBAL usize ARENA_DEFAULT_COMMIT_AMOUNT  = KIB(64);

INTERNAL Arena *arena_create(ArenaParams *params);
INTERNAL void *arena_push(Arena *arena, usize size, usize align, b32 should_zero_memory);

// NOTE: These are u64s because they do logic based on the cumulative offset
INTERNAL u64 arena_position(Arena *arena);

INTERNAL void arena_pop_to(Arena *arena, u64 pop_to_position);
INTERNAL void arena_pop(Arena *arena, u64 pop_amount);
INTERNAL void arena_clear(Arena *arena);
INTERNAL void arena_release(Arena *arena);

INTERNAL TempArena temp_begin(Arena *arena);
INTERNAL void temp_end(TempArena temp);

#define ARENA_ALLOC(...)                                                       \
  arena_create(&(ArenaParams){ .reserve_amount = ARENA_DEFAULT_RESERVE_AMOUNT, \
                               .commit_amount  = ARENA_DEFAULT_COMMIT_AMOUNT,  \
                               __VA_ARGS__ })

#define PUSH_ARRAY_NO_ZERO_ALIGNED(arena, T, count, align) \
  (T *)arena_push((arena), sizeof(T) * (count), (align), 0)
#define PUSH_ARRAY_NO_ZERO(arena, T, count) \
  (T *)arena_push((arena), sizeof(T) * (count), MAX(ARCH_POINTER_SIZE, ALIGN_OF(T)), 0)
#define PUSH_ARRAY_ALIGNED(arena, T, count, align) \
  (T *)arena_push((arena), sizeof(T) * (count), align, 1)
#define PUSH_ARRAY(arena, T, count) \
  PUSH_ARRAY_ALIGNED((arena), T, count, MAX(ARCH_POINTER_SIZE, ALIGN_OF(T)))

#define PUSH_STRUCT_NO_ZERO_ALIGNED(arena, T, align) \
  PUSH_ARRAY_NO_ZERO_ALIGNED((arena), T, 1, align)
#define PUSH_STRUCT_NO_ZERO(arena, T)        PUSH_ARRAY_NO_ZERO((arena), T, 1)
#define PUSH_STRUCT_ALIGNED(arena, T, align) PUSH_ARRAY_ALIGNED((arena), T, 1, align)
#define PUSH_STRUCT(arena, T)                PUSH_ARRAY((arena), T, 1)

#endif
