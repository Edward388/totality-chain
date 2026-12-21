/-
  lib/acc/AccBilin.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), the bilinear
  grid): for a fixed line (x, h) and random directions h1, h2, the points x + a h + b h1 + a b h2. Read as row b they
  lie on the line with base x + b h1 and direction h + b h2 at parameter a; read as column a they lie on the line with
  base x + a h and direction h1 + a h2 at parameter b (bilin_eq). For b ≠ 0 the map (h1, h2) ↦ (x + b h1, h + b h2) is a
  bijection of pairs of points, so counting a test of (base, direction) over all (h1, h2) equals counting it over all
  (base, direction) (cnt_pair_aff); for every a the column direction h1 + a h2 is uniform over h1 (cnt_col_dir).
    bilin_eq, cnt_pair_aff, aff_trans, cnt_col_dir
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccStrongMaj

namespace LibAccBilin
open DetChain LibRing LibPoly LibKumTower LibAccMajVote LibAccLineFit LibAccAffBij LibAccSZMulti LibAccGridVote LibAccRowFail

variable {R : Type} (F : FFData R)

/-- **The bilinear grid point read as a row point and as a column point.** -/
theorem bilin_eq (a b : R) : ∀ x h h1 h2 : List R, x.length = h.length → x.length = h1.length → x.length = h2.length →
    aff F (aff F x b h1) a (aff F h b h2) = aff F (aff F x a h) b (aff F h1 a h2)
  | [], [], [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e, _, _ => nomatch e
  | [], [], _ :: _, _, _, e, _ => nomatch e
  | [], [], [], _ :: _, _, _, e => nomatch e
  | _ :: _, [], _, _, e, _, _ => nomatch e
  | _ :: _, _ :: _, [], _, _, e, _ => nomatch e
  | _ :: _, _ :: _, _ :: _, [], _, _, e => nomatch e
  | x0 :: x, u0 :: h, v0 :: h1, w0 :: h2, e1, e2, e3 => by
    show F.K.add (F.K.add x0 (F.K.mul b v0)) (F.K.mul a (F.K.add u0 (F.K.mul b w0))) ::
        aff F (aff F x b h1) a (aff F h b h2) =
      F.K.add (F.K.add x0 (F.K.mul a u0)) (F.K.mul b (F.K.add v0 (F.K.mul a w0))) ::
        aff F (aff F x a h) b (aff F h1 a h2)
    rw [bilin_eq a b x h h1 h2 (Nat.succ.inj e1) (Nat.succ.inj e2) (Nat.succ.inj e3)]
    have q : F.K.add (F.K.add x0 (F.K.mul b v0)) (F.K.mul a (F.K.add u0 (F.K.mul b w0))) =
        F.K.add (F.K.add x0 (F.K.mul a u0)) (F.K.mul b (F.K.add v0 (F.K.mul a w0))) := by lib_ring
    rw [q]

/-- **Counting a (base, direction) test over (h1, h2) through x + b h1, h + b h2.** -/
theorem cnt_pair_aff (t : List R → List R → Bool) (x h : List R) (b : R) (hb : b ≠ F.K.zero) (m : Nat) :
    sumN (fun h2 => cntB (fun h1 => t (aff F x b h1) (aff F h b h2)) (polysL F.els m)) (polysL F.els m) =
      sumN (fun d => cntB (fun c => t c d) (polysL F.els m)) (polysL F.els m) := by
  rw [sumN_congr' _ (fun h2 => cntB (fun c => t c (aff F h b h2)) (polysL F.els m))
    (fun h2 => cnt_aff F (fun c => t c (aff F h b h2)) x b hb m)]
  rw [sum_swap (fun h2 c => t c (aff F h b h2)), sum_swap (fun d c => t c d)]
  exact sumN_congr' _ _ (fun c => cnt_aff F (fun d => t c d) h b hb m) _

theorem aff_trans (a : R) : ∀ h1 h2 : List R, h1.length = h2.length →
    aff F h1 a h2 = aff F (aff F (LibAccIdTest.zl F h2) a h2) F.K.one h1
  | [], [], _ => rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | u0 :: h1, w0 :: h2, e => by
    show F.K.add u0 (F.K.mul a w0) :: aff F h1 a h2 =
      F.K.add (F.K.add F.K.zero (F.K.mul a w0)) (F.K.mul F.K.one u0) ::
        aff F (aff F (LibAccIdTest.zl F h2) a h2) F.K.one h1
    rw [aff_trans a h1 h2 (Nat.succ.inj e)]
    have q : F.K.add u0 (F.K.mul a w0) = F.K.add (F.K.add F.K.zero (F.K.mul a w0)) (F.K.mul F.K.one u0) := by lib_ring
    rw [q]

/-- **The column direction h1 + a h2 is uniform over h1.** -/
theorem cnt_col_dir (t : List R → Bool) (h2 : List R) (a : R) (m : Nat) (hh2 : h2 ∈ polysL F.els m) :
    cntB (fun h1 => t (aff F h1 a h2)) (polysL F.els m) = cntB t (polysL F.els m) := by
  rw [cntB_congr_mem (fun h1 => t (aff F h1 a h2))
    (fun h1 => t (aff F (aff F (LibAccIdTest.zl F h2) a h2) F.K.one h1)) _ (fun h1 hh1 => by
      rw [aff_trans F a h1 h2 (by rw [len_polysL_mem F.els m h1 hh1, len_polysL_mem F.els m h2 hh2])])]
  exact cnt_aff F t _ F.K.one F.one_ne m

end LibAccBilin

#print axioms LibAccBilin.bilin_eq
#print axioms LibAccBilin.cnt_pair_aff
#print axioms LibAccBilin.aff_trans
#print axioms LibAccBilin.cnt_col_dir
