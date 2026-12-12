/-
  lib/ExpLimPos.lean — T46 shared library: the exponential limit is positive, with an explicit constant
  (Archimedean ordered field, 1 ≠ 0; Q = 4).
    exp_lim_pos             |y| ≤ 1, es y → a, es (−y) → b, es (y + y) → g ⇒ 16 g − 1 + 18 e ≥ 0 for every e > 0
  The proof: (ab)² ≥ 2ab − 1, b² ≤ 16, a² ≈ g, ab ≈ 1.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimBound
import lib.ExpNegLim

namespace LibExpLimPos
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibExpMulLim
  LibExpNegLim LibExpLimBound

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- The constant 4. -/
def Q4 : R := K.add (K.add K.one (two K)) K.one

theorem q4_nn : P.nn (Q4 K) :=
  P.nn_add _ _ (P.nn_add _ _ (LibOF.nn_one K P) (LibGeomCauchy.nn_two K P)) (LibOF.nn_one K P)

include h10 in
/-- **Positivity of the exponential limit**: 16 g ≥ 1 − 18 e. -/
theorem exp_lim_pos (arch : ∀ x, ∃ n, le K P x (castN K n)) {y a b g : R} (hy : Close K P K.one y K.zero)
    (ha : SConv K P (kSp K P) (fun n => es K P F y n) a) (hb : SConv K P (kSp K P) (fun n => es K P F (K.neg y) n) b)
    (hg : SConv K P (kSp K P) (fun n => es K P F (K.add y y) n) g) :
    ∀ e, PosE K P e →
      P.nn (K.add (sub K (K.mul (K.mul (Q4 K) (Q4 K)) g) K.one) (K.mul (K.add (K.mul (Q4 K) (Q4 K)) (two K)) e)) := by
  intro e he
  have c1 := exp_neg_lim K P F h10 arch hy ha hb e he
  have c2 := exp_mul_lim K P F h10 arch hy hy ha ha hg e he
  have b4 : Close K P (Q4 K) b K.zero := exp_lim_bound4 K P F h10 (close_neg_one K P hy) hb
  have t1 : P.nn (sub K (K.mul (Q4 K) (Q4 K)) (sub K (K.mul b b) K.zero)) := (close_mul K P F h10 b4 b4).1
  have t2 := P.nn_mul _ _ (P.nn_sq a) t1
  have t3 := P.nn_sq (sub K (K.mul a b) K.one)
  have t4 : P.nn (sub K e (sub K K.one (K.mul a b))) := c1.2
  have t5 : P.nn (sub K e (sub K (K.mul a a) g)) := c2.1
  have hq := P.nn_mul _ _ (q4_nn K P) (q4_nn K P)
  have u := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ hq t5) t2) t3) (P.nn_add _ _ t4 t4)
  rw [show K.add (K.add (K.add (K.mul (K.mul (Q4 K) (Q4 K)) (sub K e (sub K (K.mul a a) g)))
      (K.mul (K.mul a a) (sub K (K.mul (Q4 K) (Q4 K)) (sub K (K.mul b b) K.zero))))
      (K.mul (sub K (K.mul a b) K.one) (sub K (K.mul a b) K.one)))
      (K.add (sub K e (sub K K.one (K.mul a b))) (sub K e (sub K K.one (K.mul a b))))
    = K.add (sub K (K.mul (K.mul (Q4 K) (Q4 K)) g) K.one) (K.mul (K.add (K.mul (Q4 K) (Q4 K)) (two K)) e) by
    unfold two; unfold sub; lib_ring] at u
  exact u

end LibExpLimPos

#print axioms LibExpLimPos.q4_nn
#print axioms LibExpLimPos.exp_lim_pos
