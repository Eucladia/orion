INTERNAL Arena *arena_create(ArenaParams *params) {
  OS_SystemInfo *sys_info      = os_system_info();
  usize allocation_granularity = sys_info->allocation_granularity;
  usize page_size              = sys_info->page_size;

  // NOTE: Windows reserves at a certain granularity level
  usize reserve_amount = POW2_ALIGN_UP(params->reserve_amount, allocation_granularity);
  usize commit_amount  = POW2_ALIGN_UP(params->commit_amount, page_size);

  void *base_pointer = os_memory_reserve(reserve_amount);

  os_memory_commit(base_pointer, commit_amount);

  // Fill out the arena header from the allocation
  Arena *arena          = base_pointer;
  arena->current        = arena;
  arena->prev           = NULL;
  arena->base_position  = 0;
  arena->position       = ARENA_HEADER_SIZE;
  arena->reserve_amount = reserve_amount;
  arena->commit_amount  = commit_amount;
  arena->reserved       = reserve_amount;
  arena->committed      = commit_amount;
  arena->free_list      = NULL;

  return arena;
}

INTERNAL void *arena_push(Arena *arena, usize size, usize align, b32 should_zero_memory) {
  Arena *current_arena = arena->current;
  // Make sure that data gets placed at a valid boundary
  usize data_start_pos     = POW2_ALIGN_UP(current_arena->position, align);
  usize data_end_pos       = data_start_pos + size;
  b32 memory_needs_zeroing = should_zero_memory;

  // Reached the end of this reserved arena, get a new arena
  if (UNLIKELY(data_end_pos > current_arena->reserved)) {
    // Find and remove a big enough chunk from the free list first
    Arena *new_block  = arena->free_list;
    Arena *prev_block = NULL;

    while (new_block) {
      usize free_block_start_pos = POW2_ALIGN_UP(new_block->position, align);
      usize free_block_end_pos   = free_block_start_pos + size;

      if (new_block->reserved >= free_block_end_pos) {
        if (prev_block) {
          prev_block->prev = new_block->prev;
        } else {
          arena->free_list = new_block->prev;
        }

        break;
      }

      prev_block = new_block;
      new_block  = new_block->prev;
    }

    // No valid blocks in the free list, allocate a new block that's big enough
    if (new_block == NULL) {
      usize space_needed   = POW2_ALIGN_UP(ARENA_HEADER_SIZE, align) + size;
      usize reserve_amount = MAX(arena->reserve_amount, space_needed);
      usize commit_amount  = MAX(arena->commit_amount, space_needed);

      new_block = ARENA_ALLOC(.reserve_amount = reserve_amount, .commit_amount = commit_amount);
      // No need to clear a new arena block
      memory_needs_zeroing = 0;
    }

    new_block->base_position = current_arena->base_position + (u64)current_arena->reserved;

    SLL_STACK_PUSH_N(arena->current, new_block, prev);
    current_arena  = new_block;
    data_start_pos = POW2_ALIGN_UP(current_arena->position, align);
    data_end_pos   = data_start_pos + size;
  }

  // Only need to zero the memory for the old, already committed pages
  usize num_bytes_to_zero = 0;

  // Alignment can push the starting position ahead the commit cursor, in which case we
  // don't need to clear any bytes because we'll get fresh pages from the OS. We
  // can guarantee this because we don't set the commit cursor back on arena pops.
  if (memory_needs_zeroing && current_arena->committed > data_start_pos) {
    num_bytes_to_zero = MIN(current_arena->committed, data_end_pos) - data_start_pos;
  }

  // Commit new pages
  if (data_end_pos > current_arena->committed) {
    usize commit_end = ALIGN_UP(data_end_pos, current_arena->commit_amount);
    // Don't commit past the reserved amount
    usize commit_end_clamped = CLAMP_TOP(commit_end, current_arena->reserved);
    usize commit_size        = commit_end_clamped - current_arena->committed;
    u8 *commit_pointer       = (u8 *)current_arena + current_arena->committed;

    os_memory_commit(commit_pointer, commit_size);

    current_arena->committed = commit_end_clamped;
  }

  void *result = NULL;

  // Move the position and give out the requested block of memory
  if (current_arena->committed >= data_end_pos) {
    result                  = (u8 *)current_arena + data_start_pos;
    current_arena->position = data_end_pos;

    MEMORY_ZERO(result, num_bytes_to_zero);
  }

  return result;
}

INTERNAL u64 arena_position(Arena *arena) {
  Arena *current_arena = arena->current;
  // Since we're returning the cumulative offset, we should use a u64
  u64 position = current_arena->base_position + (u64)current_arena->position;

  return position;
}

INTERNAL void arena_pop_to(Arena *arena, u64 pop_to_position) {
  // Clamp to the header size to make sure we don't remove the root node
  u64 clamped_pos      = CLAMP_BOTTOM(ARENA_HEADER_SIZE, pop_to_position);
  Arena *current_arena = arena->current;

  // Free the no longer needed blocks, adding them to the free list
  while (current_arena->base_position >= clamped_pos) {
    Arena *prev_arena = current_arena->prev;

    current_arena->position = ARENA_HEADER_SIZE;
    SLL_STACK_PUSH_N(arena->free_list, current_arena, prev);
    current_arena = prev_arena;
  }

  arena->current = current_arena;

  // This cast is safe since the position should fit in a usize
  usize new_position = (usize)(clamped_pos - current_arena->base_position);
  ASSERT_ALWAYS(current_arena->position >= new_position);
  current_arena->position = new_position;
}

INTERNAL void arena_pop(Arena *arena, u64 pop_amount) {
  u64 curr_pos = arena_position(arena);
  u64 new_pos  = pop_amount >= curr_pos ? 0 : curr_pos - pop_amount;

  arena_pop_to(arena, new_pos);
}

INTERNAL void arena_clear(Arena *arena) {
  arena_pop_to(arena, 0);
}

INTERNAL void arena_release(Arena *arena) {
  // Release the free list as well since it's disjoint from the main arena
  Arena *curr = arena->free_list;

  while (curr) {
    Arena *prev = curr->prev;
    os_memory_release(curr, curr->reserved);
    curr = prev;
  }

  arena->free_list = NULL;

  // Release the main arena chain now
  curr = arena->current;

  while (curr) {
    Arena *prev = curr->prev;
    os_memory_release(curr, curr->reserved);
    curr = prev;
  }
}

INTERNAL TempArena temp_begin(Arena *arena) {
  u64 position   = arena_position(arena);
  TempArena temp = (TempArena){ .arena = arena, .position = position };

  return temp;
}

INTERNAL void temp_end(TempArena temp) {
  arena_pop_to(temp.arena, temp.position);
}
