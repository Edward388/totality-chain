/-
  lib/acc/AccFrontFix.lean — T46 shared library (P vs NP cell 5' round 1741, small front gates after the fixing).
  Let P = pruneL (B nb) f L (LibAccPruneLarge) and R the greedy free blocks of the block supports of the outputs
  i < K of P. Fix every input outside the free blocks. A gate i whose cone has only small gates (frontOK) and whose
  block support meets the free block b depends only on block b (front_fix): its value is the same for any two inputs
  that agree on block b and on the non-free blocks. With LibAccBlkLit.blk_lit it is then a block function of b.
    in_blk_self, front_fix
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPruneLarge
import lib.acc.AccPolyExp

namespace LibAccFrontFix
set_option autoImplicit false
open LibAccW5SplitG (upG)
open LibAccFlatGate (memB)
open LibAccSmallLayer (chosenL)
open LibAccDepSupB (supD supDL)
open LibAccPruneLarge (pruneL frontOK)

theorem in_blk_self (B b j : Nat) (hj : j < B) : LibAccBlkLit.inBlk B b (B * b + j) = true :=
  LibAccPruneLarge.and_intro _ _ (Nat.ble_eq_true_of_le (Nat.le_add_right _ _))
    (LibAccDepSup.lt_blt _ _ (Nat.add_lt_add_left hj _))

/-- **front_fix**: after fixing the non-free blocks, a small front gate whose block support meets the free block b
    depends only on block b. -/
theorem front_fix (G B nb f K T : Nat) (hB : 0 < B) (L : List LibAccDepGen.Lay) (i : Nat) (hi : i < K) (hiG : i < G)
    (hb : LibAccDepSup.bndOK G L) (hfr : frontOK G (B * nb) f L i) (b : Nat)
    (hsb : supD G (pruneL (B * nb) f L) B i b = true)
    (hbF : memB b (chosenL (supDL G (pruneL (B * nb) f L) B K) nb T nb) = true) (v v' : Nat → Nat)
    (hfix : ∀ c j, j < B → memB c (chosenL (supDL G (pruneL (B * nb) f L) B K) nb T nb) = false →
      v (B * c + j) = v' (B * c + j))
    (hon : ∀ t, LibAccBlkLit.inBlk B b t = true → v t = v' t) : upG L v i = upG L v' i := by
  rw [LibAccPruneLarge.front_eq G (B * nb) f L v i hiG hb hfr, LibAccPruneLarge.front_eq G (B * nb) f L v' i hiG hb hfr]
  refine LibAccDepSupB.dep_blk G (pruneL (B * nb) f L) B b i hiG (LibAccPruneLarge.bnd_prune G (B * nb) f L hb) v v'
    (fun t hd hout => ?_) hon
  match LibAccPolyExp.divmod B hB t with
  | ⟨c, j, hj, e⟩ =>
    have hs : supD G (pruneL (B * nb) f L) B i c = true :=
      LibAccDepSupB.supD_true G (pruneL (B * nb) f L) B i c j hj (e ▸ hd)
    cases hm : memB c (chosenL (supDL G (pruneL (B * nb) f L) B K) nb T nb) with
    | false => rw [e]; exact hfix c j hj hm
    | true =>
      have ecb : c = b := LibAccDepSupB.dep_flatB G (pruneL (B * nb) f L) B K nb T i hi c b hs hsb hm hbF
      have hin : LibAccBlkLit.inBlk B b t = true := by rw [e, ← ecb]; exact in_blk_self B c j hj
      rw [hin] at hout
      exact Bool.noConfusion hout

end LibAccFrontFix

#print axioms LibAccFrontFix.in_blk_self
#print axioms LibAccFrontFix.front_fix
