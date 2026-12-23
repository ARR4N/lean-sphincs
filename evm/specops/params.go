package leansphincs

import (
	"bytes"

	"github.com/holiman/uint256"
)

const (
	wordBits  = 256
	wordBytes = wordBits / 8
)

// Scheme parameters, matching formal/Scheme/Spec.lean.
const (
	hashBytes = 20 // N
	adrsBytes = 22 // compressed ADRS

	forsTrees  = 17 // K
	forsHeight = 10 // A

	wotsChains       = 40 // V
	wotsPositions    = 16 // W
	wotsSteps        = wotsPositions - 1
	wotsTargetSum    = 375 // T
	wotsCounterBytes = 4

	// Heights of the hypertree layers, bottom first.
	layer0Height = 5
	layer1Height = 5
	layer2Height = 20

	digestContext = "leanSPHINCS:160-v1"
)

// Signature contents, as offsets from its first byte:
//
//	R || FORS || 3 * (WOTS+C || Merkle path)
//
// where each of the FORS trees is (secret leaf || siblings) and WOTS+C is
// (counter || chain values).
const (
	forsTreeBytes   = (1 + forsHeight) * hashBytes
	wotsValuesBytes = wotsChains * hashBytes
	wotsSigBytes    = wotsCounterBytes + wotsValuesBytes

	sigFORS       = hashBytes                              // 20
	sigLayer0WOTS = sigFORS + forsTrees*forsTreeBytes      // 3760
	sigLayer0Path = sigLayer0WOTS + wotsSigBytes           // 4564
	sigLayer1WOTS = sigLayer0Path + layer0Height*hashBytes // 4664
	sigLayer1Path = sigLayer1WOTS + wotsSigBytes           // 5468
	sigLayer2WOTS = sigLayer1Path + layer1Height*hashBytes // 5568
	sigLayer2Path = sigLayer2WOTS + wotsSigBytes           // 6372
)

// Lengths of the ABI arguments.
const (
	pkBytes  = 2 * hashBytes // P || root
	msgBytes = 40
	sigBytes = sigLayer2Path + layer2Height*hashBytes // 6772
)

// Calldata positions under the canonical encoding, which is the only one
// accepted:
//
//	  calldata pos | contents  | bytes
//	-------------- | --------- | -----
//	             0 | selector  | 4
//	             4 | pkOffset  | 32
//	            36 | msgOffset | 32
//	            68 | sigOffset | 32
//	           100 | pkLen     | 32
//	           132 | P         | 20
//	           152 | root      | 20
//	           172 | zeroes    | 24
//	           196 | msgLen    | 32
//	           228 | msg       | 40
//	           268 | zeroes    | 24
//	           292 | sigLen    | 32
//	           324 | sig       | 6772
//	          7096 | zeroes    | 12
//	          7108 | end       |
const (
	selectorBytes = 4

	pkOffsetPos  = selectorBytes
	msgOffsetPos = pkOffsetPos + wordBytes
	sigOffsetPos = msgOffsetPos + wordBytes

	pkLenPos   = sigOffsetPos + wordBytes
	pkPos      = pkLenPos + wordBytes
	rootPos    = pkPos + hashBytes
	pkPadPos   = pkPos + pkBytes
	pkPadBytes = 2*wordBytes - pkBytes

	msgLenPos   = pkPadPos + pkPadBytes
	msgPos      = msgLenPos + wordBytes
	msgPadPos   = msgPos + msgBytes
	msgPadBytes = 2*wordBytes - msgBytes

	sigLenPos   = msgPadPos + msgPadBytes
	sigPos      = sigLenPos + wordBytes
	sigPadPos   = sigPos + sigBytes
	sigPadBytes = (wordBytes - sigBytes%wordBytes) % wordBytes

	calldataBytes = sigPadPos + sigPadBytes // 7108
)

// Memory used for the message digest, the contents of which are no longer
// needed once hashed:
//
//	R || P || root || frame || msg
const (
	digestPMem     = hashBytes
	digestRootMem  = digestPMem + hashBytes
	digestFrameMem = digestRootMem + hashBytes
	digestMsgMem   = digestFrameMem + hashBytes
	digestBytes    = digestMsgMem + msgBytes // 120
)

// Memory used thereafter:
//
//	mem pos | contents
//	------- | --------
//	      0 | hash buffer: P || ADRS || 1 or 2 nodes, or P || ADRS || msg || counter
//	   0x60 | aggregation buffer: P || ADRS || 17 FORS roots or 40 WOTS+C chain ends
//	  0x3c0 | WOTS+C chain values, copied from the signature
//
// Values shorter than a word are left-aligned and written with a regular
// MSTORE, in ascending order such that each write replaces the excess bytes of
// the last. Every hashed range ends before the final excess.
//
// ADRS words are the exception as they are right-aligned to the 22 bytes of the
// ADRS. The 10 bytes above them therefore overwrite the second half of P, so
// MUST be equal to it; see [pTailShift].
const (
	nodeOffset     = hashBytes + adrsBytes    // from the start of either buffer
	adrsWordOffset = nodeOffset - wordBytes   // from the start of either buffer
	hash1NodeBytes = nodeOffset + hashBytes   // 62
	hash2NodeBytes = nodeOffset + 2*hashBytes // 82

	// P is at 0.
	adrsMem       = adrsWordOffset
	leftNodeMem   = nodeOffset // also a lone node
	rightNodeMem  = leftNodeMem + hashBytes
	adrsWord2LSB  = adrsMem + wordBytes - 1 - word2Shift/8
	adrsWord3LSB  = adrsMem + wordBytes - 1
	encodingBytes = hash1NodeBytes + wotsCounterBytes // 66

	aggregateMem     = 0x60 // P
	aggregateADRSMem = aggregateMem + adrsWordOffset
	aggregateOutMem  = aggregateMem + nodeOffset
	forsPKBytes      = nodeOffset + forsTrees*hashBytes  // 382
	wotsPKBytes      = nodeOffset + wotsChains*hashBytes // 842

	wotsValuesMem = 0x3c0
)

// The bit positions of the fields in the word written to memory for an ADRS:
//
//	+-----------+-------+--------+------+---------+-------+-------+
//	| P[10..19] | layer |  tree  | type | keypair | word2 | word3 |
//	+-----------+-------+--------+------+---------+-------+-------+
//	bytes: 10       1       8       1        4        4       4
//
// For Merkle nodes, word2 is the height and word3 the index at said height. For
// WOTS+C chains they are the chain and the step, respectively.
const (
	word2Shift   = 32
	keypairShift = 64
	typeShift    = 96
	treeShift    = 104
	layerShift   = 168
	pTailShift   = 176
)

// ADRS types. The type of a WOTS+C chain is zero so an ADRS word with only a
// layer, tree, and keypair is that of step 0 of chain 0.
const (
	typeWOTSPK    = 1
	typeTree      = 2
	typeFORSTree  = 3
	typeFORSRoots = 4
	typeEncoding  = 7
)

// adrsField returns v << shift, for ORing with an ADRS word.
func adrsField(v uint64, shift uint) uint256.Int {
	x := uint256.NewInt(v)
	return *x.Lsh(x, shift)
}

// Message digest contents:
//
//	    bits | contents
//	-------- | --------
//	 255..86 | 17 * 10-bit FORS leaf indices
//	  85..73 | ignored
//	  72..48 | tree (at layer 0)
//	  47..45 | ignored
//	  44..40 | leaf (at layer 0)
//	   39..0 | ignored
const (
	digestTreeShift = 48
	digestLeafShift = 40

	treeMask      = 1<<(layer1Height+layer2Height) - 1
	leafMask      = 1<<layer0Height - 1 // also for layer 1, which has the same height
	forsIndexMask = 1<<forsHeight - 1
)

// hashShift is the number of excess bits in a word carrying a left-aligned
// hash.
const hashShift = wordBits - 8*hashBytes

// frame returns the domain separator of the message digest, left-aligned in a
// word: 0x00 || len(context) || context.
func frame() []byte {
	f := make([]byte, wordBytes)
	f[1] = byte(len(digestContext))
	copy(f[2:], digestContext)
	return f
}

// Constants for summing the 40 WOTS+C digits (nibbles) in parallel.
var (
	lowNibbles    = bytes.Repeat([]byte{0x0f}, hashBytes)
	lowBytes      = bytes.Repeat([]byte{0x00, 0xff}, hashBytes/2)
	sumMultiplier = bytes.Repeat([]byte{0x00, 0x01}, hashBytes/2)
)

const (
	sumLaneBits = 16
	sumLaneMask = 1<<sumLaneBits - 1
	// The most significant of the lanes holds the total.
	sumShift = 8*hashBytes - sumLaneBits
)
