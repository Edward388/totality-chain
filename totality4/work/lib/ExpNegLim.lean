/-
  lib/ExpNegLim.lean — T46 shared library: g(x) g(−x) = 1 for the exponential limits, |x| ≤ 1, up to any e > 0
  (Archimedean ordered field, 1 ≠ 0).
    es_add_neg              es (x + (−x)) n = es 0 n
    exp_neg_lim             es x n → gx, es (−x) n → gm ⇒ |gx gm − 1| ≤ e for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpMulLim
import lib.ExpZero

namespace LibExpNegLim
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpMulLim LibExpZero

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem es_add_neg (x : R) (n : Nat) : es K P F (K.add x (K.neg x)) n = es K P F K.zero n := by
  rw [show K.add x (K.neg x) = K.zero by lib_ring]

theorem close_neg_one {x : R} (hx : Close K P K.one x K.zero) : Close K P K.one (K.neg x) K.zero := by
  have t := close_neg K P hx
  rw [show K.neg K.zero = K.zero by lib_ring] at t
  exact t

include h10 in
/-- **g(x) g(−x) = 1** (approximate form). -/
theorem exp_neg_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) {x gx gm : R} (hx : Close K P K.one x K.zero)
    (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx)
    (hgm : SConv K P (kSp K P) (fun n => es K P F (K.neg x) n) gm) :
    ∀ e, PosE K P e → Close K P e (K.mul gx gm) K.one := fun e he => by
  -- the limit of es 0 n is 1
  have h0 : SConv K P (kSp K P) (fun n => es K P F (K.add x (K.neg x)) n) K.one := fun e' he' =>
    ⟨1, fun n hn => by
      obtain ⟨j, hj⟩ := Nat.le.dest hn
      show Close K P e' (es K P F (K.add x (K.neg x)) n) K.one
      rw [es_add_neg K P F x n, ← hj, show 1 + j = j + 1 by lib_nat, es_zero K P F j]
      exact close_refl K P he'.1 K.one⟩
  have c := exp_mul_lim K P F h10 arch hx (close_neg_one K P hx) hgx hgm h0 e he
  exact c

end LibExpNegLim

#print axioms LibExpNegLim.es_add_neg
#print axioms LibExpNegLim.close_neg_one
#print axioms LibExpNegLim.exp_neg_lim
