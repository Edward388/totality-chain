/-
  lib/SinCosLip.lean — T46 shared library: the cosine and sine partial sums are 3-Lipschitz on |x| ≤ 1
  (ordered field, 1 ≠ 0).
    fsum_diff_close         |a_k − b_k| ≤ c_k ⇒ |Σ a − Σ b| ≤ Σ c
    ce_nn                   k/k! ≥ 0
    cs_lip, sn_lip          |x|, |y| ≤ 1, |x − y| ≤ d ⇒ |cs x n − cs y n|, |sn x n − sn y n| ≤ 3 d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SinCosSeries
import lib.ExpLip
import lib.SeriesLin

namespace LibSinCosLip
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibSConvPoly LibExpBound LibExpLip LibLeibnizTest
  LibSinCosSeries

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_diff_close (a b c : Nat → R) (h : ∀ k, Close K P (c k) (a k) (b k)) :
    ∀ n, Close K P (fsum K c n) (fsum K a n) (fsum K b n)
  | 0 => close_refl K P P.nn_zero K.zero
  | n + 1 => close_add K P (fsum_diff_close a b c h n) (h n)

include h10 in
theorem ce_nn (k : Nat) : P.nn (ce K P F k) := P.nn_mul _ _ (LibOF.nn_castN K P k) (et_one_nn K P F h10 k)

theorem sgn_diff (s u v : R) : sub K (K.mul s u) (K.mul s v) = K.mul s (sub K u v) := by unfold sub; lib_ring

include F h10 in
theorem d_nn {x y d : R} (hd : Close K P d x y) : P.nn d := by
  apply LibCauchy.nn_of_two K P F h10
  have t := P.nn_add _ _ hd.1 hd.2
  rw [show K.add (sub K d (sub K x y)) (sub K d (sub K y x)) = K.add d d by unfold sub; lib_ring] at t
  exact t

include F h10 in
theorem term_close {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (k m : Nat) :
    Close K P (K.mul d (ce K P F m)) (K.mul (sgn K k) (et K P F x m)) (K.mul (sgn K k) (et K P F y m)) := by
  apply close_of_sub K P
  rw [sgn_diff K]
  exact sgn_close K P (close_sub K P (et_diff_close K P F h10 hx hy hd m)) k

include F h10 in
theorem sum_le {d : R} (hdn : P.nn d) (f : Nat → Nat) (hf : ∀ n, le K P (fsum K (fun k => ce K P F (f k)) n)
      (fsum K (ce K P F) (2 * n))) (n : Nat) :
    le K P (fsum K (fun k => K.mul d (ce K P F (f k))) n) (K.mul d (K.add K.one (two K))) := by
  rw [LibSeriesLin.fsum_smul K d (fun k => ce K P F (f k)) n]
  exact le_mul_left K P hdn (le_trans K P (hf n) (fsum_ce_le K P F h10 (2 * n)))

include F h10 in
/-- **The cosine partial sums are 3-Lipschitz on |x| ≤ 1.** -/
theorem cs_lip {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (n : Nat) :
    Close K P (K.mul d (K.add K.one (two K))) (cs K P F x n) (cs K P F y n) :=
  close_mono K P (sum_le K P F h10 (d_nn K P F h10 hd) (fun k => 2 * k)
      (fun n => (fsum_even_le K P (ce K P F) (ce_nn K P F h10) n).1) n)
    (fsum_diff_close K P _ _ _ (fun k => term_close K P F h10 hx hy hd k (2 * k)) n)

include F h10 in
/-- **The sine partial sums are 3-Lipschitz on |x| ≤ 1.** -/
theorem sn_lip {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (n : Nat) :
    Close K P (K.mul d (K.add K.one (two K))) (sn K P F x n) (sn K P F y n) :=
  close_mono K P (sum_le K P F h10 (d_nn K P F h10 hd) (fun k => 2 * k + 1)
      (fun n => (fsum_even_le K P (ce K P F) (ce_nn K P F h10) n).2) n)
    (fsum_diff_close K P _ _ _ (fun k => term_close K P F h10 hx hy hd k (2 * k + 1)) n)

end LibSinCosLip

#print axioms LibSinCosLip.fsum_diff_close
#print axioms LibSinCosLip.ce_nn
#print axioms LibSinCosLip.sgn_diff
#print axioms LibSinCosLip.d_nn
#print axioms LibSinCosLip.term_close
#print axioms LibSinCosLip.sum_le
#print axioms LibSinCosLip.cs_lip
#print axioms LibSinCosLip.sn_lip
