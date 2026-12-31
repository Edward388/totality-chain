/-
  lib/acc/AccFlatBlk.lean — T46 shared library (P vs NP cell 5' round 1722, wires_to_gates step (ii), block form).
  Inputs are grouped in blocks of B (for W5: one layer = 25 edge bits; block of input t = dv B t). A gate of the
  exact-sum layered model (LibAccW5SplitG.layG) whose support meets the free blocks only in block b is, once every
  input of a non-free block is fixed, a function of the B inputs of block b (flat_blk). The free set may also be
  read as a predicate on inputs; flat_blk_pt reduces to LibAccFlatGate.flat_gate when B = 1.
    blk_eq, flat_blk, flat_blk_pt
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFlatGate

namespace LibAccFlatBlk
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5SplitG (layG)

/-- an input in block b is B b + j with j < B. -/
theorem blk_eq (B t : Nat) : t = B * dv B t + md B t := LibMod.spec B t

/-- **flat_blk_pt**: the statement for any block map (e.g. the identity: LibAccFlatGate.flat_gate). -/
theorem flat_blk_pt (R : Nat) (w h : Nat → Nat → Nat) (i : Nat) (blk : Nat → Nat) (b : Nat) (frB : Nat → Bool)
    (v v' : Nat → Nat)
    (hone : ∀ t, t < R → w i t ≠ 0 → frB (blk t) = true → blk t = b)
    (hoff : ∀ t, t < R → frB (blk t) = false → v t = v' t)
    (hb : ∀ t, t < R → blk t = b → v t = v' t) :
    layG R w h v i = layG R w h v' i := by
  show h i (gsum (fun t => w i t * v t) R) = h i (gsum (fun t => w i t * v' t) R)
  rw [gsum_congr (fun t => w i t * v t) (fun t => w i t * v' t) R (fun t ht => ?_)]
  cases Nat.decEq (w i t) 0 with
  | isTrue h0 => show w i t * v t = w i t * v' t; rw [h0, Nat.zero_mul, Nat.zero_mul]
  | isFalse h0 =>
    show w i t * v t = w i t * v' t
    cases e : frB (blk t) with
    | true => rw [hb t ht (hone t ht h0 e)]
    | false => rw [hoff t ht e]

/-- **a gate seeing one free block** is a function of that block once the other blocks are fixed. -/
theorem flat_blk (B R : Nat) (w h : Nat → Nat → Nat) (i b : Nat) (frB : Nat → Bool) (v v' : Nat → Nat)
    (hone : ∀ t, t < R → w i t ≠ 0 → frB (dv B t) = true → dv B t = b)
    (hoff : ∀ t, t < R → frB (dv B t) = false → v t = v' t)
    (hb : ∀ t, t < R → dv B t = b → v t = v' t) :
    layG R w h v i = layG R w h v' i :=
  flat_blk_pt R w h i (dv B) b frB v v' hone hoff hb

end LibAccFlatBlk

#print axioms LibAccFlatBlk.blk_eq
#print axioms LibAccFlatBlk.flat_blk_pt
#print axioms LibAccFlatBlk.flat_blk
