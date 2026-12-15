-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Permutation.RussoExtremalHeap
import Batteries.Tactic.OpenPrivate

open Equiv Equiv.Perm
open D5.S3.Combinatorics.Permutation

open private slot orderedSweep executeSwaps cyclicPartner cyclicSweep parkingStarts
  parkingPartner penultimateItem penultimateSweep actualU literalZ topParkingItem
  extremalTopPartner extremalSweep sweepStates sweepArrays from Target

private theorem orderedSweep_eq {α : Type*} (lower : List (α × α)) (top : α)
    (partner : ℕ → α) (rounds : ℕ) :
    orderedSweep lower top partner rounds =
      RussoHeapLowerSweep.orderedSweep lower top partner rounds := by
  induction rounds with
  | zero => simp only [orderedSweep, RussoHeapLowerSweep.orderedSweep]
  | succ rounds ih => simp only [orderedSweep, RussoHeapLowerSweep.orderedSweep, ih]

private theorem executeSwaps_eq {α : Type*} [DecidableEq α] (swaps : List (α × α))
    (start : Perm α) :
    executeSwaps swaps start = RussoHeapLowerSweep.executeSwaps swaps start := by
  unfold executeSwaps RussoHeapLowerSweep.executeSwaps
  congr 1 <;> (funext state pair; cases pair; rfl)

private theorem cyclicPartner_eq (n : ℕ) [NeZero n] (k : ℕ) :
    cyclicPartner n k = RussoHeapLowerSweep.cyclicPartner n k := by
  funext j
  simp only [cyclicPartner, RussoHeapLowerSweep.cyclicPartner, slot, RussoHeapLowerSweep.slot]

private theorem cyclicSweep_eq (n : ℕ) [NeZero n] (k : ℕ) :
    cyclicSweep n k = RussoHeapLowerSweep.cyclicSweep n k := by
  induction k with
  | zero => simp only [cyclicSweep, RussoHeapLowerSweep.cyclicSweep]
  | succ k ih =>
      simp only [cyclicSweep, RussoHeapLowerSweep.cyclicSweep, ih, orderedSweep_eq,
        cyclicPartner_eq, slot, RussoHeapLowerSweep.slot]

open private RussoHeapLowerSweep.parkingStarts in RussoHeapLowerSweep.parkingPartner in
private theorem parkingStarts_eq {α : Type*} [DecidableEq α] (C : Perm α) (top : α)
    (item : ℕ → α) (rounds : ℕ) :
    parkingStarts C top item rounds = RussoHeapLowerSweep.parkingStarts C top item rounds := by
  induction rounds with
  | zero => simp only [parkingStarts, RussoHeapLowerSweep.parkingStarts]
  | succ rounds ih => simp only [parkingStarts, RussoHeapLowerSweep.parkingStarts, ih]

private theorem parkingPartner_eq {α : Type*} [DecidableEq α] (C : Perm α) (top : α)
    (item : ℕ → α) :
    parkingPartner C top item = RussoHeapLowerSweep.parkingPartner C top item := by
  funext j
  simp only [parkingPartner, RussoHeapLowerSweep.parkingPartner, parkingStarts_eq]

private theorem penultimateItem_eq (n : ℕ) [NeZero n] :
    penultimateItem n = RussoHeapLowerSweep.penultimateItem n := by
  funext j
  simp only [penultimateItem, RussoHeapLowerSweep.penultimateItem, slot, RussoHeapLowerSweep.slot]

private theorem penultimateSweep_eq (n : ℕ) [NeZero n] :
    penultimateSweep n = RussoHeapLowerSweep.penultimateSweep n := by
  simp only [penultimateSweep, RussoHeapLowerSweep.penultimateSweep, orderedSweep_eq,
    cyclicSweep_eq, executeSwaps_eq, parkingPartner_eq, penultimateItem_eq,
    slot, RussoHeapLowerSweep.slot]

private theorem actualU_eq (n : ℕ) [NeZero n] :
    actualU n = RussoHeapLowerSweep.actualU n := by
  simp only [actualU, RussoHeapLowerSweep.actualU, executeSwaps_eq, penultimateSweep_eq]

private theorem literalZ_eq (n : ℕ) [NeZero n] :
    literalZ n = RussoHeapLowerSweep.literalZ n := by
  simp only [literalZ, RussoHeapLowerSweep.literalZ, actualU_eq]

private theorem topParkingItem_eq (n : ℕ) [NeZero n] :
    topParkingItem n = RussoExtremalHeap.topParkingItem n := by
  funext j
  simp only [topParkingItem, RussoExtremalHeap.topParkingItem, literalZ_eq,
    slot, RussoHeapLowerSweep.slot]

private theorem extremalTopPartner_eq (n : ℕ) [NeZero n] :
    extremalTopPartner n = RussoExtremalHeap.extremalTopPartner n := by
  funext j
  simp only [extremalTopPartner, RussoExtremalHeap.extremalTopPartner, parkingPartner_eq,
    actualU_eq, topParkingItem_eq, slot, RussoHeapLowerSweep.slot]

private theorem extremalSweep_eq (n : ℕ) [NeZero n] :
    extremalSweep n = RussoExtremalHeap.extremalSweep n := by
  simp only [extremalSweep, RussoExtremalHeap.extremalSweep, cyclicSweep_eq, orderedSweep_eq,
    penultimateSweep_eq, extremalTopPartner_eq, slot, RussoHeapLowerSweep.slot]

private theorem sweepStates_eq {α : Type*} [DecidableEq α] (swaps : List (α × α))
    (start : Perm α) :
    sweepStates swaps start = RussoHeapLowerSweep.sweepStates swaps start := by
  unfold sweepStates RussoHeapLowerSweep.sweepStates
  congr 1 <;> (funext state pair; cases pair; rfl)

private theorem sweepArrays_eq {α : Type*} [DecidableEq α] (swaps : List (α × α))
    (start : Perm α) :
    sweepArrays swaps start = RussoExtremalHeap.sweepArrays swaps start := by
  simp only [sweepArrays, RussoExtremalHeap.sweepArrays, sweepStates_eq]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, extremalSweep_eq, sweepArrays_eq, executeSwaps_eq,
    literalZ_eq, extremalTopPartner_eq, actualU_eq, penultimateSweep_eq, orderedSweep_eq,
    slot, RussoHeapLowerSweep.slot] using RussoExtremalHeap.result
