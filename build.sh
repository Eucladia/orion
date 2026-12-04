#!/usr/bin/env bash
set -eu

# ----- Output
BUILD_DIR="out"
SOURCE="src/orion/main.c"
BINARY_NAME="orion"
OUTPUT_PATH=

# ----- Compiler stuff
CC="clang"
CC_COMMON="-std=c99 -Isrc/ -Wall -Wpedantic -Wno-initializer-overrides"
RELEASE_FLAGS="-O2 -DBUILD_DEBUG=0 -gline-tables-only"
DEBUG_FLAGS="-O0 -DBUILD_DEBUG=1 -g -fsanitize=address,undefined"
FLAGS=

# ----- Build config
RUN=false
RELEASE=false

# ----- Misc
# Automate generating the compile_commands.json file for the LSP
WRITE_COMPDB=false

# ----- Collect args
for arg in "$@"; do
  case "$arg" in
    release)   RELEASE=true        ;;
    run)       RUN=true            ;;
    gcc|clang) CC="$arg"           ;;
    compdb)    WRITE_COMPDB=true   ;;
  esac
done

if $RELEASE; then
  FLAGS=$RELEASE_FLAGS
else
  FLAGS=$DEBUG_FLAGS
fi

OUTPUT_PATH="$BUILD_DIR/$BINARY_NAME"

# ----- Generate the compilation database for the LSP
if $WRITE_COMPDB; then
  TARGET_SOURCES=(src/orion/main.c)

  {
    printf '[\n'
    first=1
    for i in "${!TARGET_SOURCES[@]}"; do
      src=${TARGET_SOURCES[$i]}
      if [ "$first" -eq 1 ]; then first=0; else printf ',\n'; fi
      printf '  {\n'
      printf '    "directory": "%s",\n' "$PWD"
      printf '    "command": "%s %s %s -c %s",\n' "$CC" "$CC_COMMON" "$FLAGS" "$src"
      printf '    "file": "%s"\n' "$src"
      printf '  }'
    done
    printf '\n]\n'
  } > compile_commands.json

  printf "[CDB]: Wrote compile_commands.json file.\n\n"
fi

# ----- Output and run
mkdir -p "$BUILD_DIR"

$CC $CC_COMMON $FLAGS -o "$OUTPUT_PATH" "$SOURCE"

if $RUN; then
  ./"$BUILD_DIR/$BINARY_NAME"
fi
