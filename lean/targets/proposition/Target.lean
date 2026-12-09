import Mathlib

open Equiv Equiv.Perm

-- Paper positions are one-based. A level with top slot k has k + 1 positions.
private abbrev slot (n : ℕ) [NeZero n] (i : ℕ) : Fin n := Fin.ofNat n i

-- Section 3.1: the initial lower call, then one physical swap and a lower call per round.
private def orderedSweep {α : Type*} (lower : List (α × α)) (top : α) (s : ℕ → α) :
    ℕ → List (α × α)
  | 0 => lower
  | j + 1 => orderedSweep lower top s j ++ (s j, top) :: lower

private def executeSwaps {α : Type*} [DecidableEq α] (swaps : List (α × α)) (start : Perm α) :
    Perm α :=
  swaps.foldl (fun state (a, b) => swap a b * state) start

-- Definition 3, with the round index j also zero-based.
private def cyclicPartner (n : ℕ) [NeZero n] (k j : ℕ) : Fin n :=
  slot n (if k % 2 = 0 then 0 else if j = 0 then k - 1 else if j + 1 = k then 0 else j)

private def cyclicSweep (n : ℕ) [NeZero n] : ℕ → List (Fin n × Fin n)
  | 0 => []
  | k + 1 =>
    orderedSweep (cyclicSweep n k) (slot n (k + 1)) (cyclicPartner n (k + 1)) (k + 1)

-- Theorem 18(a): move the prescribed item into the top slot after the lower call.
private def parkingStarts {α : Type*} [DecidableEq α] (C : Perm α) (top : α) (e : ℕ → α) :
    ℕ → Perm α
  | 0 => 1
  | j + 1 =>
    let θ := parkingStarts C top e j
    swap (C (θ (e j))) top * C * θ

private def parkingPartner {α : Type*} [DecidableEq α] (C : Perm α) (top : α) (e : ℕ → α)
    (j : ℕ) : α :=
  C (parkingStarts C top e j (e j))

-- Definition 22: the residue-two order at level n - 1, with m = (n - 2) / 2.
private def penultimateItem (n : ℕ) [NeZero n] (j : ℕ) : Fin n :=
  let m := (n - 2) / 2
  slot n (if j < m then j else 3 * m - 1 - j)

private def penultimateSweep (n : ℕ) [NeZero n] : List (Fin n × Fin n) :=
  let lower := cyclicSweep n (n-3)
  let top := slot n (n-2)
  orderedSweep lower top (parkingPartner (executeSwaps lower 1) top (penultimateItem n)) (n-2)

private def actualU (n : ℕ) [NeZero n] : Perm (Fin n) :=
  executeSwaps (penultimateSweep n) 1

private def literalZ (n : ℕ) [NeZero n] : Perm (Fin n) :=
  actualU n ^ (-(n : ℤ)) * Fin.revPerm

private def topParkingItem (n : ℕ) [NeZero n] (j : ℕ) : Fin n :=
  (literalZ n ^ (j+1)) (slot n (n-1))

private def extremalTopPartner (n : ℕ) [NeZero n] (j : ℕ) : Fin n :=
  parkingPartner (actualU n) (slot n (n-1)) (topParkingItem n) j

private def extremalSweep (n : ℕ) [NeZero n] : List (Fin n × Fin n) :=
  if n = 2 then cyclicSweep n 1
  else orderedSweep (penultimateSweep n) (slot n (n-1)) (extremalTopPartner n) (n-1)

-- States map items to positions. Their inverses are the emitted arrays.
private def sweepStates {α : Type*} [DecidableEq α] (swaps : List (α × α)) (start : Perm α) :
    List (Perm α) :=
  swaps.scanl (fun state (a, b) => swap a b * state) start

private def sweepArrays {α : Type*} [DecidableEq α] (swaps : List (α × α)) (start : Perm α) :
    List (Perm α) :=
  (sweepStates swaps start).map Inv.inv

/-- Russo, arXiv:2611.22780v1, §10 item 1, residue-two extremal sweep. -/
def wishpool_target_prop : Prop :=
  (extremalSweep 2 = [(0, 1)] ∧ sweepArrays (extremalSweep 2) 1 = [1, Fin.revPerm]) ∧
    ∀ (n : ℕ) (hn : 2 ≤ n), n % 4 = 2 →
      letI : NeZero n := ⟨by omega⟩
      let swaps := extremalSweep n
      let emitted := sweepArrays swaps 1
      emitted.head? = some 1 ∧
        emitted.Nodup ∧
        (∀ array : Perm (Fin n), array ∈ emitted) ∧
        emitted.length = n.factorial ∧
        emitted.IsChain (fun p q => ∃ a b, a ≠ b ∧ q = p * swap a b) ∧
        (∀ i : ℕ, emitted[i+1]? = (emitted[i]?).bind fun array =>
          swaps[i]?.map fun ab => array * swap ab.1 ab.2) ∧
        emitted.getLast? = some Fin.revPerm ∧
        (executeSwaps swaps 1)⁻¹ = Fin.revPerm ∧
        (∀ array : Perm (Fin n), array = Fin.revPerm ∨
          Pi.Lex (· < ·) (· < ·) (fun i => array i) (fun i => Fin.rev i)) ∧
      (∀ ab ∈ swaps, ab.1 ≠ ab.2) ∧
      (6 ≤ n →
        (literalZ n).IsCycleOn Set.univ ∧
        Function.Bijective (fun j : Fin n => (literalZ n ^ j.val) (slot n (n-1))) ∧
        (∀ j < n-1, (extremalTopPartner n j).val < n-1) ∧
        executeSwaps swaps 1 = actualU n ^ n * literalZ n ∧
        actualU n ^ n * literalZ n = Fin.revPerm ∧
        (∀ j < n-1,
          let lower := penultimateSweep n
          let previous := orderedSweep lower (slot n (n-1)) (extremalTopPartner n) j
          let last := executeSwaps previous 1
          let τ := swap (extremalTopPartner n j) (slot n (n-1))
          sweepArrays (orderedSweep lower (slot n (n-1)) (extremalTopPartner n) (j+1)) 1 =
              sweepArrays previous 1 ++ sweepArrays lower (τ * last) ∧
            (sweepArrays previous 1).getLast? = some last⁻¹ ∧
            (sweepArrays lower (τ * last)).head? = some (last⁻¹ * τ)))
