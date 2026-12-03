# SPDX-License-Identifier: Apache-2.0
CC ?= gcc
CFLAGS := -std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow
SANFLAGS := -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer

all: build/doily_bridge build/fuzz_doily

build:
	mkdir -p build

build/doily_bridge: src/doily_bridge.c | build
	$(CC) $(CFLAGS) src/doily_bridge.c -o build/doily_bridge

build/fuzz_doily: src/fuzz_doily.c | build
	$(CC) $(CFLAGS) src/fuzz_doily.c -o build/fuzz_doily

test: build/doily_bridge
	./build/doily_bridge --verify

sanitize: src/doily_bridge.c src/fuzz_doily.c | build
	$(CC) $(SANFLAGS) src/doily_bridge.c -o build/doily_bridge_san
	$(CC) $(SANFLAGS) src/fuzz_doily.c -o build/fuzz_doily_san
	./build/doily_bridge_san --verify
	./build/fuzz_doily_san 100000

# Optional clang libFuzzer harness (requires clang with libfuzzer runtime)
libfuzzer: src/libfuzzer_doily.c | build
	clang -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=fuzzer,address,undefined src/libfuzzer_doily.c -o build/libfuzzer_doily
	./build/libfuzzer_doily -runs=50000

clean:
	rm -rf build

.PHONY: all test sanitize libfuzzer clean
