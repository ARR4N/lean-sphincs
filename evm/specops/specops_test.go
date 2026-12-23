package leansphincs

import (
	"bytes"
	"encoding/hex"
	"os"
	"testing"
)

// TestMatchesGeas demonstrates that [RuntimeCode] is equivalent to
// asm/main.eas. The .hex file is itself checked against the latter by
// `make check`.
func TestMatchesGeas(t *testing.T) {
	const path = "../bytecode/leansphincs.hex"
	buf, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("os.ReadFile(%q) error %v", path, err)
	}
	want, err := hex.DecodeString(string(bytes.TrimSpace(buf)))
	if err != nil {
		t.Fatalf("hex.DecodeString([contents of %q]) error %v", path, err)
	}

	code, err := RuntimeCode()
	if err != nil {
		t.Fatalf("RuntimeCode() error %v", err)
	}
	got, err := code.Compile()
	if err != nil {
		t.Fatalf("RuntimeCode().Compile() error %v", err)
	}

	if bytes.Equal(got, want) {
		return
	}
	i := 0
	for i < min(len(got), len(want)) && got[i] == want[i] {
		i++
	}
	t.Errorf(
		"RuntimeCode().Compile() got %d bytes; want %d; first difference at byte %d: got %#x…; want %#x…",
		len(got), len(want), i, got[i:min(i+16, len(got))], want[i:min(i+16, len(want))],
	)
}
