// Package leansphincs is a [specops] translation of the leanSPHINCS verifier
// contract, asm/main.eas, prioritising readability. It compiles to identical
// bytecode.
package leansphincs

import "github.com/arr4n/specops"

// Protects the standard (i.e. non-dot) import of specops, which is required
// for doc links to resolve.
var _ = specops.Code{}
