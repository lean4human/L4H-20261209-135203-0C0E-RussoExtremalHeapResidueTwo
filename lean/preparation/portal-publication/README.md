# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does Russo’s extremal Heap sweep work for sizes congruent to 2 modulo 4?

## Original statement

    Let \(n\ge 2\) be a natural number with \(n\equiv 2\pmod 4\). Start Russo’s extremal Heap sweep at the identity array. Does the prescribed sweep emit every permutation exactly once, in a list of length \(n!\) whose consecutive arrays differ by the recorded transposition of two distinct positions, and finish at reversal, the lexicographically greatest array? At \(n=2\) the sweep is the single swap of the two positions, with the identity and reversal emitted in that order.
    
    For \(n\ge 6\), let \(U\) be the net permutation of the prescribed penultimate call and let \(T\) be reversal. Prove that \(Z_n=U^{-n}T\) is an \(n\)-cycle, so that \(Z_n^j(n)\) for \(0\le j<n\) lists the parked items in block order. Show that each top-level swap partner lies below position \(n\), that the emitted list is the ordered concatenation of lower calls joined by those recorded swaps, and that the sweep has net state \(U^n Z_n=T\).

## Source or original work

    Luís M. S. Russo, Heap-type permutation generation with a prescribed final arrangement, arXiv:2611.22780v1 (2026). §10 item 1 (printed p. 20). Definition 22 and Theorem 23(a)–(b) are on p. 16, with the bounded check in Theorem 23(c) on p. 17 and the residue-two discussion on p. 18.

## Definitions and assumptions

    Use the emission rule of §3.1 and the cyclic schedule of Definition 3 through level \(n-2\). For \(n\ge6\), level \(n-1\) parks the items in the printed order \(1,\ldots,m,n-2,n-3,\ldots,m+1\), where \(m=(n-2)/2\). Compute the physical swap partners of levels \(n-1\) and \(n\) by Theorem 18(a). States send items to positions and each physical swap acts by left composition. Emitted arrays are the inverse states. The Lean carrier is \(\mathrm{Fin}\,n\), where index \(i\) denotes printed position or item \(i+1\).
