/-
  lib/acc/AccBlkLit.lean — T46 shared library (P vs NP cell 5' round 1736, step (k1) of round 1735).
  A 0/1-valued function g of the input bits x that, for x equal to a fixed x0 outside block b (bits B b + j, j < B),
  depends only on the bits of block b (blkDep) is the composite of a function of the block code with the block
  (blk_extract): g x = g (patch x0 B b (dec B (enc (shift x B b) B))). With LibAccBlkFun.blk_fun the same value is
  computed by the two ACC layers L1 B M, L2 B f on the block bits (blk_lit), for (B+1)^2 <= M. This is how a small
  gate that sees one free W5 block is replaced, inside the large-gate-only reduction, by 2^B + 1 ACC gates of
  depth 2 (exact sums, so the zero test of AccG is respected).
    inBlk, shift, patch, blkDep, in_blk, patch_in, patch_out, blk_extract, bI_inj, blk_lit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkFun
import lib.acc.AccDepSup

namespace LibAccBlkLit
set_option autoImplicit false
open LibAccAkOracle (enc dec dec_enc)
open LibAccW5Split (bI)
open LibAccW5SplitG (upG)

/-- t lies in block b of size B. -/
def inBlk (B b t : Nat) : Bool := Nat.ble (B * b) t && Nat.blt t (B * b + B)

/-- the bits of block b, shifted to positions 0 .. B-1. -/
def shift (x : Nat → Bool) (B b : Nat) : Nat → Bool := fun j => x (B * b + j)

/-- x0 outside block b, y (shifted back) inside. -/
def patch (x0 : Nat → Bool) (B b : Nat) (y : Nat → Bool) : Nat → Bool :=
  fun t => cond (inBlk B b t) (y (t - B * b)) (x0 t)

/-- g depends only on block b, among inputs equal to x0 outside the block. -/
def blkDep (g : (Nat → Bool) → Nat) (x0 : Nat → Bool) (B b : Nat) : Prop :=
  ∀ x x', (∀ t, inBlk B b t = false → x t = x0 t) → (∀ t, inBlk B b t = false → x' t = x0 t) →
    (∀ t, inBlk B b t = true → x t = x' t) → g x = g x'

theorem in_blk (B b t : Nat) (h : inBlk B b t = true) : ∃ j, j < B ∧ t = B * b + j := by
  have h1 : Nat.ble (B * b) t = true := LibAccDepSup.and_l h
  have h2 : Nat.blt t (B * b + B) = true := LibAccDepSup.and_r h
  match Nat.le.dest (Nat.le_of_ble_eq_true h1) with
  | ⟨j, hj⟩ =>
    refine ⟨j, ?_, hj.symm⟩
    have lt : B * b + j < B * b + B := by rw [hj]; exact Nat.le_of_ble_eq_true h2
    exact Nat.lt_of_add_lt_add_left lt

theorem patch_in (x0 y : Nat → Bool) (B b t : Nat) (h : inBlk B b t = true) (j : Nat) (ht : t = B * b + j) :
    patch x0 B b y t = y j := by
  show cond (inBlk B b t) (y (t - B * b)) (x0 t) = y j
  rw [h, ht]
  show y (B * b + j - B * b) = y j
  rw [LibAccW5Mask.sub_left' (B * b) j]

theorem patch_out (x0 y : Nat → Bool) (B b t : Nat) (h : inBlk B b t = false) : patch x0 B b y t = x0 t := by
  show cond (inBlk B b t) (y (t - B * b)) (x0 t) = x0 t
  rw [h]; rfl

/-- **blk_extract**: g is a function of the block code. -/
theorem blk_extract (g : (Nat → Bool) → Nat) (x0 : Nat → Bool) (B b : Nat) (hd : blkDep g x0 B b) (x : Nat → Bool)
    (hx : ∀ t, inBlk B b t = false → x t = x0 t) :
    g x = g (patch x0 B b (dec B (enc (shift x B b) B))) :=
  hd x _ hx (fun t ht => patch_out x0 _ B b t ht) (fun t ht => by
    match in_blk B b t ht with
    | ⟨j, hj, e⟩ =>
      rw [patch_in x0 _ B b t ht j e, dec_enc (shift x B b) B j hj]
      show x t = x (B * b + j)
      rw [← e])

theorem bI_inj (a c : Bool) (h : bI a = bI c) : a = c := by
  cases a <;> cases c
  · rfl
  · exact Nat.noConfusion h
  · exact Nat.noConfusion h
  · rfl

/-- **blk_lit**: such a 0/1-valued g is computed by the two ACC layers of blk_fun on the block bits. -/
theorem blk_lit (B M : Nat) (hM : (B + 1) * (B + 1) ≤ M) (gh : (Nat → Bool) → Bool) (x0 : Nat → Bool) (b : Nat)
    (hd : blkDep (fun x => bI (gh x)) x0 B b) (x : Nat → Bool) (hx : ∀ t, inBlk B b t = false → x t = x0 t) (i : Nat) :
    upG [LibAccBlkFun.L1 B M, LibAccBlkFun.L2 B (fun p => gh (patch x0 B b (dec B p)))]
      (fun t => bI (shift x B b t)) i = bI (gh x) := by
  rw [LibAccBlkFun.blk_fun B M hM _ (shift x B b) i]
  exact congrArg bI (bI_inj _ _ (blk_extract (fun x => bI (gh x)) x0 B b hd x hx)).symm

end LibAccBlkLit

#print axioms LibAccBlkLit.in_blk
#print axioms LibAccBlkLit.patch_in
#print axioms LibAccBlkLit.patch_out
#print axioms LibAccBlkLit.blk_extract
#print axioms LibAccBlkLit.bI_inj
#print axioms LibAccBlkLit.blk_lit
