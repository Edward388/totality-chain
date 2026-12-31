/-
  lib/acc/AccFrontLit.lean — T46 shared library (P vs NP cell 5' round 1742, a small front gate as a block function).
  With the non-free blocks fixed to x0 (LibAccFrontFix), a gate i whose cone has only small gates and whose block support
  meets the free block b is computed from block b alone by two wide layers (LibAccBlkFun.L1, L2; LibAccBlkLit.blk_lit):
  front_lit. Its truth value is gate L i x = (output of i is nonzero).
    blk_eq, gate, front_lit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFrontFix

namespace LibAccFrontLit
set_option autoImplicit false
open LibAccPrune (bI)
open LibAccW5SplitG (upG)
open LibAccFlatGate (memB)
open LibAccSmallLayer (chosenL)
open LibAccDepSupB (supD supDL)
open LibAccPruneLarge (pruneL frontOK)
open LibAccBlkLit (inBlk shift patch blkDep)
open LibAccAkOracle (dec)

/-- a position B*c+j (j < B) lies in block b only when c = b. -/
theorem blk_eq (B b c j : Nat) (hj : j < B) (h : inBlk B b (B * c + j) = true) : c = b :=
  match LibAccBlkLit.in_blk B b _ h with
  | ⟨j', hj', e⟩ => by
    cases Nat.lt_or_ge c b with
    | inl hc =>
      have a1 : B * c + j < B * c + B := Nat.add_lt_add_left hj _
      have a2 : B * c + B ≤ B * b := Nat.mul_le_mul_left B hc
      have a3 : B * b ≤ B * c + j := Nat.le_trans (Nat.le_add_right _ j') (Nat.le_of_eq e.symm)
      exact absurd (Nat.lt_of_lt_of_le a1 (Nat.le_trans a2 a3)) (Nat.lt_irrefl _)
    | inr hc =>
      cases Nat.lt_or_ge b c with
      | inl hb' =>
        have a1 : B * b + j' < B * b + B := Nat.add_lt_add_left hj' _
        have a2 : B * b + B ≤ B * c := Nat.mul_le_mul_left B hb'
        have a3 : B * c ≤ B * b + j' := Nat.le_trans (Nat.le_add_right _ j) (Nat.le_of_eq e)
        exact absurd (Nat.lt_of_lt_of_le a1 (Nat.le_trans a2 a3)) (Nat.lt_irrefl _)
      | inr hb' => exact Nat.le_antisymm hb' hc

/-- the truth value of gate i on input x: its output is nonzero. -/
def gate (L : List LibAccDepGen.Lay) (i : Nat) (x : Nat → Bool) : Bool := !(Nat.beq (upG L (fun t => bI (x t)) i) 0)

/-- **front_lit**: with the non-free blocks fixed to x0, a small front gate meeting the free block b is computed from
    block b by two wide layers. -/
theorem front_lit (G B nb f K T M : Nat) (hB : 0 < B) (hM : (B + 1) * (B + 1) ≤ M) (L : List LibAccDepGen.Lay)
    (i : Nat) (hi : i < K) (hiG : i < G) (hb : LibAccDepSup.bndOK G L) (hfr : frontOK G (B * nb) f L i) (b : Nat)
    (hsb : supD G (pruneL (B * nb) f L) B i b = true)
    (hbF : memB b (chosenL (supDL G (pruneL (B * nb) f L) B K) nb T nb) = true) (x0 x : Nat → Bool)
    (hx : ∀ t, inBlk B b t = false → x t = x0 t) (i' : Nat) :
    upG [LibAccBlkFun.L1 B M, LibAccBlkFun.L2 B (fun p => gate L i (patch x0 B b (dec B p)))]
      (fun t => bI (shift x B b t)) i' = bI (gate L i x) := by
  refine LibAccBlkLit.blk_lit B M hM (gate L i) x0 b (fun x1 x2 h1 h2 h12 => ?_) x hx i'
  have e : upG L (fun t => bI (x1 t)) i = upG L (fun t => bI (x2 t)) i :=
    LibAccFrontFix.front_fix G B nb f K T hB L i hi hiG hb hfr b hsb hbF _ _ (fun c j hj hm => by
      have hn : inBlk B b (B * c + j) = false := by
        cases hq : inBlk B b (B * c + j) with
        | false => rfl
        | true =>
          have ecb := blk_eq B b c j hj hq
          rw [ecb, hbF] at hm
          exact Bool.noConfusion hm
      show bI (x1 (B * c + j)) = bI (x2 (B * c + j))
      rw [h1 _ hn, h2 _ hn]) (fun t ht => congrArg bI (h12 t ht))
  show bI (!(Nat.beq (upG L (fun t => bI (x1 t)) i) 0)) = bI (!(Nat.beq (upG L (fun t => bI (x2 t)) i) 0))
  rw [e]

end LibAccFrontLit

#print axioms LibAccFrontLit.blk_eq
#print axioms LibAccFrontLit.front_lit
