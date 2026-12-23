package leansphincs

import (
	"fmt"

	"github.com/arr4n/specops/stack"
	"github.com/arr4n/specops/types"

	. "github.com/arr4n/specops" //lint:ignore ST1001 SpecOps DSL is designed to be dot-imported
)

// Conventions used throughout:
//
//   - Comments of the form [x, y, z] describe the stack, top first.
//   - Stack items that are read repeatedly are named with [Inverted] DUPs, which
//     count from the bottom of the stack so are unaffected by items above them.
//     Every function that uses them declares its own as positions change.
//   - Every JUMP and JUMPI is followed by [stack.ExpectDepth], mirrored by
//     [stack.SetDepth] after the respective JUMPDEST. The same is true of code
//     that falls through to a JUMPDEST.
//   - Only the 20 most significant bytes of a node on the stack are meaningful.
//     The rest MUST be excluded from hashes and comparisons.

const (
	verifyJumpDest = JUMPDEST("verify")
	// Subroutines
	wotsJumpDest      = JUMPDEST("WOTS+C public key from signature")
	wotsChainJumpDest = JUMPDEST("WOTS+C chain")
)

// RuntimeCode returns the runtime code of a contract implementing
//
//	verify(bytes pk, bytes message, bytes sig) returns (bool)
//
// It reverts if the calldata isn't the canonical ABI encoding of arguments with
// the correct lengths, or if the call value is non-zero. In all other cases it
// returns whether the signature is valid.
func RuntimeCode() (Code, error) {
	chain, err := wotsChainSubroutine()
	if err != nil {
		return nil, err
	}
	return Code{
		requireCanonicalCall(),

		JUMPDEST(verifyJumpDest), stack.SetDepth(0),
		messageDigest(),
		stack.ExpectDepth(7), // [forsADRS, digest, keypairADRS, layer0ADRS, leaf0, tree0, pTail]
		forsPublicKey(),
		stack.ExpectDepth(6), // [forsPK, keypairADRS, layer0ADRS, leaf0, tree0, pTail]
		layer0(),
		stack.ExpectDepth(3), // [root0, tree0, pTail]
		layer1(),
		stack.ExpectDepth(3), // [root1, tree1, pTail]
		layer2(),
		stack.ExpectDepth(1), // [root2]
		returnBool(
			Fn(ISZERO,
				Fn(SHR,
					PUSH(hashShift),
					Fn(XOR, Fn(CALLDATALOAD, PUSH(rootPos)) /*root2*/),
				),
			),
		),

		wotsSubroutine(),
		chain,
	}, nil
}

// returnBool returns ok, which MUST be 0 or 1, from the contract.
func returnBool(ok types.Bytecoder) Code {
	return Code{
		Fn(MSTORE, PUSH0, ok),
		Fn(RETURN, PUSH0, PUSH(wordBytes)),
	}
}

// requireCanonicalCall jumps to [verifyJumpDest] i.f.f. the call value is zero
// and the calldata is the canonical encoding of a call to verify(), otherwise
// it reverts.
func requireCanonicalCall() Code {
	const verifySig = "verify(bytes,bytes,bytes)"

	// All checks are accumulated in a single value, which is zero i.f.f. they
	// all pass, as this is cheaper than a JUMPI for each.
	accumulate := func(bad types.Bytecoder) types.Bytecoder {
		return Fn(OR, bad /*accumulator*/)
	}
	wordIsNot := func(pos, want int) types.Bytecoder {
		return Fn(XOR, PUSH(want), Fn(CALLDATALOAD, PUSH(pos)))
	}
	nonZero := func(pos, numBytes int) types.Bytecoder {
		return Fn(SHR, PUSH(wordBits-8*numBytes), Fn(CALLDATALOAD, PUSH(pos)))
	}

	return Code{
		CALLVALUE, // [bad]
		accumulate(Fn(XOR,
			PUSHSelector(verifySig),
			Fn(SHR, PUSH(wordBits-8*selectorBytes), Fn(CALLDATALOAD, PUSH0)),
		)),
		accumulate(Fn(XOR, PUSH(calldataBytes), CALLDATASIZE)),
		// ABI offsets are relative to the end of the selector.
		accumulate(wordIsNot(pkOffsetPos, pkLenPos-selectorBytes)),
		accumulate(wordIsNot(msgOffsetPos, msgLenPos-selectorBytes)),
		accumulate(wordIsNot(sigOffsetPos, sigLenPos-selectorBytes)),
		accumulate(wordIsNot(pkLenPos, pkBytes)),
		accumulate(wordIsNot(msgLenPos, msgBytes)),
		accumulate(wordIsNot(sigLenPos, sigBytes)),
		accumulate(nonZero(pkPadPos, pkPadBytes)),
		accumulate(nonZero(msgPadPos, msgPadBytes)),
		accumulate(nonZero(sigPadPos, sigPadBytes)),
		stack.ExpectDepth(1), // [bad]

		Fn(JUMPI, PUSH(verifyJumpDest), Fn(ISZERO /*bad*/)),
		stack.ExpectDepth(0),
		// else
		Fn(REVERT, PUSH0, PUSH0),
	}
}

// messageDigest hashes the message, derives all values that are independent of
// the signature's nodes, and initialises both hash buffers.
//
//	[] -> [forsADRS, digest, keypairADRS, layer0ADRS, leaf0, tree0, pTail]
func messageDigest() Code {
	const (
		pTail       = Inverted(DUP1)
		tree0       = Inverted(DUP2)
		leaf0       = Inverted(DUP3)
		layer0ADRS  = Inverted(DUP4)
		keypairADRS = Inverted(DUP5)
	)
	return Code{
		// R || P || root || frame || msg
		Fn(MSTORE, PUSH0, Fn(CALLDATALOAD, PUSH(sigPos))), // R
		Fn(CALLDATALOAD, PUSH(pkPos)),                     // [P]
		Fn(MSTORE, PUSH(digestPMem), DUP1),
		Fn(MSTORE, PUSH(digestRootMem), Fn(CALLDATALOAD, PUSH(rootPos))),
		Fn(MSTORE, PUSH(digestFrameMem), PUSH(frame())),
		Fn(MSTORE, PUSH(digestMsgMem), Fn(CALLDATALOAD, PUSH(msgPos))),
		Fn(MSTORE, PUSH(digestMsgMem+wordBytes), Fn(CALLDATALOAD, PUSH(msgPos+wordBytes))),
		Fn(KECCAK256, PUSH0, PUSH(digestBytes)), // [digest, P]

		SWAP1, // [P, digest]
		Fn(MSTORE, PUSH0, DUP1),
		Fn(MSTORE, PUSH(aggregateMem), DUP1),
		Fn(SHL, PUSH(pTailShift), Fn(SHR, PUSH(hashShift) /*P*/)), // [pTail, digest]

		SWAP1, // [digest, pTail]
		Fn(AND, PUSH(treeMask), Fn(SHR, PUSH(digestTreeShift), DUP1)),
		SWAP1, // [digest, tree0, pTail]
		Fn(AND, PUSH(leafMask), Fn(SHR, PUSH(digestLeafShift), DUP1)),
		SWAP1, // [digest, leaf0, tree0, pTail]

		Fn(OR, pTail, Fn(SHL, PUSH(treeShift), tree0)), // layer = 0 is implicit
		SWAP1, // [digest, layer0ADRS, leaf0, tree0, pTail]
		Fn(OR, layer0ADRS, Fn(SHL, PUSH(keypairShift), leaf0)), // [keypairADRS, digest, layer0ADRS, …]

		Fn(MSTORE,
			PUSH(aggregateADRSMem),
			Fn(OR, PUSH(adrsField(typeFORSRoots, typeShift)), DUP1),
		),
		SWAP1, // [digest, keypairADRS, layer0ADRS, …]
		Fn(OR, PUSH(adrsField(typeFORSTree, typeShift)), keypairADRS), // [forsADRS, digest, keypairADRS, layer0ADRS, …]
	}
}

// forsPublicKey computes the roots of all FORS trees and hashes them into the
// FORS public key, which is the message signed by layer 0 of the hypertree.
//
//	[forsADRS, digest, …5 others] -> [forsPK, …5 others]
func forsPublicKey() Code {
	var trees Code
	for i := range forsTrees {
		trees = append(trees, forsTree(i), stack.ExpectDepth(7))
	}
	return Code{
		trees,
		POP, POP, // forsADRS, digest
		Fn(KECCAK256, PUSH(aggregateMem), PUSH(forsPKBytes)),
	}
}

// forsTree computes the root of a single FORS tree and stores it in the
// aggregation buffer, leaving the stack unchanged.
func forsTree(tree int) Code {
	const (
		digest   = Inverted(DUP6)
		forsADRS = Inverted(DUP7) // word2 = word3 = 0
		// Leaves are numbered consecutively across all trees such that, at every
		// height, `index` is unique to the (tree, node) pair while its least
		// significant bit is still the position of the node in its pair.
		index = Inverted(DUP8)
	)
	leafPos := sigPos + sigFORS + tree*forsTreeBytes
	siblingPos := func(height int) int { return leafPos + height*hashBytes }

	c := Code{
		Fn(OR,
			PUSH(tree<<forsHeight),
			Fn(AND,
				PUSH(forsIndexMask),
				Fn(SHR, PUSH(wordBits-(tree+1)*forsHeight), digest),
			),
		), // [index, forsADRS, …]

		// Leaf, at height 0
		Fn(MSTORE, PUSH(leftNodeMem), Fn(CALLDATALOAD, PUSH(leafPos))),
		Fn(MSTORE, PUSH(adrsMem), Fn(OR, index, forsADRS)),
		Fn(KECCAK256, PUSH0, PUSH(hash1NodeBytes)), // [node, index, forsADRS, …]
		stack.ExpectDepth(9),
	}
	for h := 1; h < forsHeight; h++ {
		c = append(c, merkleParent(h, siblingPos(h), index, forsADRS))
	}
	return append(c,
		// The root is as for all other nodes except that its index is known.
		storeSiblings(siblingPos(forsHeight), index),
		POP, // [forsADRS, …]
		Fn(MSTORE,
			PUSH(adrsMem),
			Fn(OR, PUSH(forsHeight<<word2Shift|tree), DUP1 /*forsADRS*/),
		),
		Fn(MSTORE,
			PUSH(aggregateOutMem+tree*hashBytes),
			Fn(KECCAK256, PUSH0, PUSH(hash2NodeBytes)),
		),
	)
}

// heightInStack returns the number of stack items up to and including v, from
// the bottom. It is therefore the stack depth when v is the top item.
func heightInStack(v Inverted) stack.ExpectDepth {
	return stack.ExpectDepth(v-Inverted(DUP1)) + 1
}

// storeSiblings stores a node and its sibling, sourced from calldata, in the
// hash buffer. The order is determined by the least-significant bit of the
// node's index, which MUST be immediately below it on the stack.
//
//	[node, index, …] -> [index, …]
func storeSiblings(siblingPos int, index Inverted) Code {
	var (
		// Every sibling is only used once so the label is unique.
		ordered = JUMPDEST(fmt.Sprintf("ordered siblings; calldata %d", siblingPos))
		depth   = heightInStack(index) + 2
	)
	return Code{
		Fn(CALLDATALOAD, PUSH(siblingPos)), // [sibling, node, index, …]
		Fn(JUMPI,
			PUSH(ordered),
			Fn(AND, index, PUSH(1)), // node is on the right
		),
		depth,
		// else
		SWAP1, // [node, sibling, index, …]
		depth,

		JUMPDEST(ordered), stack.SetDepth(depth), // [left, right, index, …]
		Fn(MSTORE, PUSH(leftNodeMem) /*left*/),
		Fn(MSTORE, PUSH(rightNodeMem) /*right*/),
	}
}

// merkleParent replaces a node with its parent, which is at the specified
// height, and updates the index accordingly. The word2 and word3 fields of adrs
// MUST be zero.
//
//	[node, index, …] -> [parent, index>>1, …]
func merkleParent(height, siblingPos int, index, adrs Inverted) Code {
	return Code{
		storeSiblings(siblingPos, index),
		Fn(SHR, PUSH(1) /*index*/), // [index>>1, …]
		Fn(MSTORE,
			PUSH(adrsMem),
			Fn(OR, index, Fn(OR, PUSH(height<<word2Shift), adrs)),
		),
		Fn(KECCAK256, PUSH0, PUSH(hash2NodeBytes)),
		heightInStack(index) + 1,
	}
}

// merkleRoot computes the root of a hypertree tree from one of its leaves. The
// arguments specify the locations of the `leaf` and `adrs` stack items.
//
//	[node, leaf, adrs, …] -> [root, …]
func merkleRoot(height, pathPos int, leaf, adrs Inverted) Code {
	siblingPos := func(h int) int { return pathPos + (h-1)*hashBytes }

	var c Code
	for h := 1; h < height; h++ {
		c = append(c, merkleParent(h, siblingPos(h), leaf, adrs))
	}
	return append(c,
		// The root is as for all other nodes except that its index is always 0.
		storeSiblings(siblingPos(height), leaf),
		POP, // [adrs, …]
		Fn(MSTORE, PUSH(adrsMem), Fn(OR, PUSH(height<<word2Shift) /*adrs*/)),
		Fn(KECCAK256, PUSH0, PUSH(hash2NodeBytes)),
	)
}

// callWOTS calls [wotsSubroutine], which returns to the specified JUMPDEST.
// There MUST be exactly `others` items on the stack below the arguments.
//
//	[keypairADRS, message, returnTo, …others] -> [wotsPK, …others]
func callWOTS(sigOffset int, returnTo JUMPDEST, others uint) Code {
	return Code{
		Fn(JUMP, PUSH(wotsJumpDest), PUSH(sigPos+sigOffset)),
		stack.ExpectDepth(others + 4), // [wotsSigPos, keypairADRS, message, returnTo, …others]

		JUMPDEST(returnTo), stack.SetDepth(others + 1),
	}
}

// layer0 computes the root of the bottom hypertree layer, which signs the FORS
// public key.
//
//	[forsPK, keypairADRS, layer0ADRS, leaf0, tree0, pTail] -> [root0, tree0, pTail]
func layer0() Code {
	const returnTo = JUMPDEST("layer 0 after WOTS+C")
	const (
		treeADRS = Inverted(DUP3)
		leaf0    = Inverted(DUP4)
	)
	return Code{
		PUSH(returnTo),
		SWAP2,                                // [keypairADRS, forsPK, returnTo, layer0ADRS, leaf0, tree0, pTail]
		callWOTS(sigLayer0WOTS, returnTo, 4), // [wotsPK, layer0ADRS, leaf0, tree0, pTail]

		SWAP1,
		Fn(OR, PUSH(adrsField(typeTree, typeShift)) /*layer0ADRS*/), // [treeADRS, wotsPK, leaf0, tree0, pTail]
		stack.Permute(1, 2, 0),                                      // [wotsPK, leaf0, treeADRS, tree0, pTail]
		merkleRoot(layer0Height, sigPos+sigLayer0Path, leaf0, treeADRS),
	}
}

// layer1 computes the root of the middle hypertree layer, which signs the root
// of layer 0.
//
//	[root0, tree0, pTail] -> [root1, tree1, pTail]
func layer1() Code {
	const returnTo = JUMPDEST("layer 1 after WOTS+C")
	const (
		pTail      = Inverted(DUP1)
		layer1ADRS = Inverted(DUP2) // after being swapped with root0
		treeADRS   = Inverted(DUP3) // after WOTS+C
		tree1      = Inverted(DUP3) // before WOTS+C
		leaf1      = Inverted(DUP4)
	)
	return Code{
		SWAP1, // [tree0, root0, pTail]
		Fn(SHR, PUSH(layer1Height), DUP1),
		SWAP1,
		Fn(AND, PUSH(leafMask) /*tree0*/), // [leaf1, tree1, root0, pTail]
		Fn(OR,
			PUSH(adrsField(1, layerShift)),
			Fn(OR, pTail, Fn(SHL, PUSH(treeShift), tree1)),
		),
		SWAP3, // [root0, leaf1, tree1, layer1ADRS, pTail]

		PUSH(returnTo),
		SWAP1,
		Fn(OR, layer1ADRS, Fn(SHL, PUSH(keypairShift), leaf1)), // [keypairADRS, root0, returnTo, leaf1, tree1, layer1ADRS, pTail]
		callWOTS(sigLayer1WOTS, returnTo, 4),                   // [wotsPK, leaf1, tree1, layer1ADRS, pTail]

		SWAP3,
		Fn(OR, PUSH(adrsField(typeTree, typeShift)) /*layer1ADRS*/), // [treeADRS, leaf1, tree1, wotsPK, pTail]
		stack.Permute(3, 1, 0, 2),                                   // [wotsPK, leaf1, treeADRS, tree1, pTail]
		merkleRoot(layer1Height, sigPos+sigLayer1Path, leaf1, treeADRS),
	}
}

// layer2 computes the root of the top hypertree layer, which signs the root of
// layer 1. There is only a single tree so the input tree1 is the leaf.
//
//	[root1, leaf2, pTail] -> [root2]
func layer2() Code {
	const returnTo = JUMPDEST("layer 2 after WOTS+C")
	const (
		layer2ADRS = Inverted(DUP1) // before WOTS+C
		treeADRS   = Inverted(DUP1) // after WOTS+C
		leaf2      = Inverted(DUP2)
	)
	return Code{
		SWAP2,
		Fn(OR, PUSH(adrsField(2, layerShift)) /*pTail*/), // tree = 0 is implicit
		SWAP2,                                            // [root1, leaf2, layer2ADRS]

		PUSH(returnTo),
		SWAP1,
		Fn(OR, layer2ADRS, Fn(SHL, PUSH(keypairShift), leaf2)), // [keypairADRS, root1, returnTo, leaf2, layer2ADRS]
		callWOTS(sigLayer2WOTS, returnTo, 2),                   // [wotsPK, leaf2, layer2ADRS]

		SWAP2,
		Fn(OR, PUSH(adrsField(typeTree, typeShift)) /*layer2ADRS*/),
		SWAP2, // [wotsPK, leaf2, treeADRS]
		merkleRoot(layer2Height, sigPos+sigLayer2Path, leaf2, treeADRS),
	}
}

// wotsSubroutine computes a WOTS+C public key from a signature. If the digits of
// the message encoding don't have the required sum then the contract returns
// false instead of the subroutine returning to the caller.
//
//	[wotsSigPos, keypairADRS, message, returnTo, …] -> [wotsPK, …]
//
// All stack depths exclude the caller's other items, so [Inverted] opcodes are
// relative to returnTo.
func wotsSubroutine() Code {
	return Code{
		JUMPDEST(wotsJumpDest), stack.SetDepth(4),
		wotsDigits(),
		stack.ExpectDepth(4), // [evenDigits, oddDigits, wotsSigPos, returnTo]
		requireDigitSum(),
		stack.ExpectDepth(4), // unchanged
		wotsPublicKey(),
		stack.ExpectDepth(2), // [wotsPK, returnTo]
		SWAP1,
		JUMP,
		stack.ExpectDepth(1),
	}
}

// wotsDigits hashes the message and counter to determine the digit (nibble) of
// each chain, and prepares the ADRS words in both hash buffers. Digits are split
// into those at even and odd indices, each in the low nibble of a byte; both
// arrays are right-aligned.
//
//	[wotsSigPos, keypairADRS, message, returnTo] -> [evenDigits, oddDigits, wotsSigPos, returnTo]
func wotsDigits() Code {
	const (
		wotsSigPos  = Inverted(DUP2) // after being swapped with message
		keypairADRS = Inverted(DUP3)
	)
	return Code{
		// P || ADRS || message || counter
		Fn(MSTORE,
			PUSH(adrsMem),
			Fn(OR, PUSH(adrsField(typeEncoding, typeShift)), keypairADRS),
		),
		SWAP2, // [message, keypairADRS, wotsSigPos, returnTo]
		Fn(MSTORE, PUSH(leftNodeMem) /*message*/),
		Fn(MSTORE, PUSH(rightNodeMem), Fn(CALLDATALOAD, wotsSigPos)), // counter is first
		Fn(KECCAK256, PUSH0, PUSH(encodingBytes)),                    // [encoding, keypairADRS, wotsSigPos, returnTo]

		SWAP1,
		Fn(MSTORE,
			PUSH(aggregateADRSMem),
			Fn(OR, PUSH(adrsField(typeWOTSPK, typeShift)), DUP1 /*keypairADRS*/),
		),
		// Chain ADRS, also zeroing word2 and word3, of which only the least
		// significant bytes are modified from here on.
		Fn(MSTORE, PUSH(adrsMem) /*keypairADRS*/),

		Fn(SHR, PUSH(hashShift) /*encoding*/), // [digits, wotsSigPos, returnTo]
		Fn(AND, PUSH(lowNibbles), DUP1),
		SWAP1, // [digits, oddDigits, wotsSigPos, returnTo]
		Fn(AND, PUSH(lowNibbles), Fn(SHR, PUSH(4) /*digits*/)),
	}
}

// requireDigitSum returns false from the contract unless the sum of all digits
// is as required. The stack is unchanged.
//
//	[evenDigits, oddDigits, …2 others]
func requireDigitSum() Code {
	const (
		oddDigits  = Inverted(DUP3)
		evenDigits = Inverted(DUP4)
		sumOK      = JUMPDEST("WOTS+C digit sum ok")
	)
	return Code{
		// Overflow of a lane is impossible as the total is at most 40*15 = 600.
		Fn(ADD, evenDigits, oddDigits), // [sums, …] in 20 lanes of 8 bits
		Fn(AND, PUSH(lowBytes), DUP1),
		SWAP1,
		Fn(AND, PUSH(lowBytes), Fn(SHR, PUSH(8) /*sums*/)),
		ADD, // [sums, …] in 10 lanes of 16 bits
		Fn(JUMPI,
			PUSH(sumOK),
			Fn(EQ,
				PUSH(wotsTargetSum),
				Fn(AND,
					PUSH(sumLaneMask),
					Fn(SHR,
						PUSH(sumShift),
						// Each lane becomes the sum of itself and all lower ones.
						Fn(MUL, PUSH(sumMultiplier) /*sums*/),
					),
				),
			),
		),
		stack.ExpectDepth(4),
		// else
		returnBool(PUSH0),

		JUMPDEST(sumOK), stack.SetDepth(4),
	}
}

// wotsPublicKey completes all chains and hashes their ends into the public key.
//
//	[evenDigits, oddDigits, wotsSigPos, returnTo] -> [wotsPK, returnTo]
func wotsPublicKey() Code {
	const (
		// After SWAP2
		evenDigits = Inverted(DUP2)
		oddDigits  = Inverted(DUP3)
	)

	var chains Code
	for i := range wotsChains {
		digits := evenDigits
		if i%2 == 1 {
			digits = oddDigits
		}
		done := JUMPDEST(fmt.Sprintf("WOTS+C chain %d done", i))

		chains = append(chains,
			Fn(MSTORE8, PUSH(adrsWord2LSB), PUSH(i)), // chain
			Fn(JUMP,
				PUSH(wotsChainJumpDest),
				Fn(BYTE, PUSH(wordBytes-hashBytes+i/2), digits),
				Fn(MLOAD, PUSH(wotsValuesMem+i*hashBytes)),
				PUSH(done),
			),
			stack.ExpectDepth(6), // [digit, value, done, oddDigits, evenDigits, returnTo]

			JUMPDEST(done), stack.SetDepth(4), // [chainEnd, oddDigits, evenDigits, returnTo]
			Fn(MSTORE, PUSH(aggregateOutMem+i*hashBytes) /*chainEnd*/),
		)
	}

	return Code{
		SWAP2, // [wotsSigPos, oddDigits, evenDigits, returnTo]
		Fn(ADD, PUSH(wotsCounterBytes) /*wotsSigPos*/),
		PUSH(wotsValuesBytes),
		SWAP1,
		Fn(CALLDATACOPY, PUSH(wotsValuesMem) /*wotsSigPos + 4, wotsValuesBytes*/),
		stack.ExpectDepth(3), // [oddDigits, evenDigits, returnTo]

		chains,
		POP, POP, // oddDigits, evenDigits
		Fn(KECCAK256, PUSH(aggregateMem), PUSH(wotsPKBytes)),
	}
}

// wotsChainSubroutine completes a WOTS+C chain by performing steps [digit,15).
// All steps are unrolled and executed sequentially after jumping to the first
// one required. The chain number MUST already be in the ADRS in memory.
//
//	[digit, value, returnTo, …] -> [chainEnd, …]
//
// As with [wotsSubroutine], stack depths exclude the caller's other items.
func wotsChainSubroutine() (Code, error) {
	// PC is the first opcode, so offsets into the steps are relative to it.
	jumpToStep := Fn(JUMP, Fn(ADD, PC /*offset*/))

	var steps Code
	for i := range wotsSteps {
		steps = append(steps, wotsChainStep(i))
	}
	offsets, err := wotsStepOffsets(jumpToStep, steps)
	if err != nil {
		return nil, err
	}

	return Code{
		JUMPDEST(wotsChainJumpDest), stack.SetDepth(3),
		PUSH(offsets),
		SWAP1, // [digit, offsets, value, returnTo]
		BYTE,  // [offset, value, returnTo]
		jumpToStep,
		stack.ExpectDepth(2),

		steps,
		JUMPDEST("WOTS+C chain end"), stack.SetDepth(2), // [chainEnd, returnTo]
		SWAP1,
		JUMP,
		stack.ExpectDepth(1),
	}, nil
}

// wotsChainStep performs a single step of a WOTS+C chain.
//
//	[value, returnTo] -> [value, returnTo]
func wotsChainStep(step int) Code {
	return Code{
		JUMPDEST(fmt.Sprintf("WOTS+C chain step %d", step)), stack.SetDepth(2),
		Fn(MSTORE8, PUSH(adrsWord3LSB), PUSH(step)),
		Fn(MSTORE, PUSH(leftNodeMem) /*value*/),
		Fn(KECCAK256, PUSH0, PUSH(hash1NodeBytes)),
		stack.ExpectDepth(2),
	}
}

// wotsStepOffsets returns a word in which the byte at index i is the offset of
// the i'th step's JUMPDEST from the start of jumpToStep, which immediately
// precedes the steps. The last offset is that of the end of the steps.
func wotsStepOffsets(jumpToStep types.Bytecoder, steps Code) ([]byte, error) {
	offsets := make([]byte, wordBytes)
	var offset int
	for i, c := range append(Code{jumpToStep}, steps...) {
		// The absolute depth is irrelevant but the compiler rejects underflow.
		compiled, err := Code{stack.SetDepth(3), c}.Compile()
		if err != nil {
			return nil, fmt.Errorf("compiling to determine offset of WOTS+C chain step %d: %w", i, err)
		}
		offset += len(compiled)
		if offset > 0xff {
			return nil, fmt.Errorf("offset %d of WOTS+C chain step %d overflows a byte", offset, i)
		}
		offsets[i] = byte(offset)
	}
	return offsets, nil
}
