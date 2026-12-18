#!/usr/bin/env bash
set -eu

# All entry points
ORION_SOURCE="src/orion/orion_main.c"
TESTS_SOURCE="src/tests/tests_main.c"
SCRATCH_SOURCE="src/scratch/scratch_main.c"
TARGET_SOURCES=("$ORION_SOURCE" "$TESTS_SOURCE" "$SCRATCH_SOURCE") 

# ----- Output
BUILD_DIR="out"
SOURCE="$ORION_SOURCE"
BINARY_NAME="orion"
OUTPUT_PATH=

# ----- Compiler stuff
CC="clang"
CC_COMMON=(-std=c99 -Isrc/ -Wall -Wpedantic -Wno-initializer-overrides -fno-omit-frame-pointer)
RELEASE_FLAGS=(-O2 -DBUILD_DEBUG=0 -gline-tables-only)
DEBUG_FLAGS=(-O0 -DBUILD_DEBUG=1 -g)
FLAGS=()
PROGRAM_ARGS=()

BUILD_GIT_HASH=$(git rev-parse --short HEAD 2>/dev/null || true)

if [ -n "$BUILD_GIT_HASH" ]; then
  CC_COMMON+=("-DBUILD_GIT_HASH=$BUILD_GIT_HASH")
fi

# ----- Build config
RUN=false
RELEASE=false
SANITIZERS=false

# ----- Misc
# Automate generating the compile_commands.json file for the LSP
WRITE_COMPDB=false

# ----- Build message info
BUILD_MODE="DEBUG"
TARGET_NAME="ORION"
SAN_TAG=""

# ----- Collect args
while [ $# -gt 0 ]; do
  case "$1" in
    --sanitizers|--san) SANITIZERS=true; SAN_TAG="[SANITIZED]"             ;;
    --compdb)           WRITE_COMPDB=true                                  ;;
    release)            RELEASE=true;    BUILD_MODE="RELEASE"              ;;
    run)                RUN=true                                           ;;
    gcc|clang)          CC="$1"                                            ;;
    test|tests)         SOURCE="$TESTS_SOURCE";   BINARY_NAME="orion_tests";   TARGET_NAME="TESTS"   ;;
    scratch)            SOURCE="$SCRATCH_SOURCE"; BINARY_NAME="orion_scratch"; TARGET_NAME="SCRATCH" ;;
    # Pass rest of the flags to program
    --)        shift; PROGRAM_ARGS=("$@"); break ;;
  esac

  shift
done

if $RELEASE; then
  DEBUG_FLAGS+=("-fsanitize=address,undefined")
else
  RELEASE_FLAGS+=("-fsanitize=address,undefined")
fi

if $RELEASE; then
  FLAGS=("${RELEASE_FLAGS[@]}")
else
  FLAGS=("${DEBUG_FLAGS[@]}")
fi

OUTPUT_PATH="$BUILD_DIR/$BINARY_NAME"

# ----- Generate the compilation database for the LSP
if $WRITE_COMPDB; then
  {
    printf '[\n'
    first=1
    for i in "${!TARGET_SOURCES[@]}"; do
      src=${TARGET_SOURCES[$i]}
      if [ "$first" -eq 1 ]; then first=0; else printf ',\n'; fi
      printf '  {\n'
      printf '    "directory": "%s",\n' "$PWD"
      printf '    "command": "%s %s %s -c %s",\n' "$CC" "${CC_COMMON[*]}" "${FLAGS[*]}" "$src"
      printf '    "file": "%s"\n' "$src"
      printf '  }'
    done
    printf '\n]\n'
  } > compile_commands.json

  printf "[BUILD][LSP]: Wrote compile_commands.json file.\n" >&2
fi

# ----- Output and run
mkdir -p "$BUILD_DIR"

TIMEFORMAT="[BUILD]$SAN_TAG[$BUILD_MODE][$TARGET_NAME]: Build compiled in %3Rs."$'\n'
time  "$CC" "${CC_COMMON[@]}" "${FLAGS[@]}" -o "$OUTPUT_PATH" "$SOURCE"

if $RUN; then
  printf "%s\n\n" "------------------------------ RUN ------------------------------" >&2

  if [ "${#PROGRAM_ARGS[@]}" -gt 0 ]; then
    ./"$OUTPUT_PATH" "${PROGRAM_ARGS[@]}"
  else
    ./"$OUTPUT_PATH"
  fi
fi
