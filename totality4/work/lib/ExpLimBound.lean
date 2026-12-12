/-
  lib/ExpLimBound.lean — T46 shared library: bounds for the exponential limit (ordered field, 1 ≠ 0).
    lim_ge                  c ≤ a_n for all n, a_n → A ⇒ c − e ≤ A for every e > 0
    exp_lim_bound           |x| ≤ 1, es x n → g ⇒ |g| ≤ 3 + e
    exp_lim_bound4          |x| ≤ 1, es x n → g ⇒ |g| ≤ 4
    exp_lim_ge              x ≥ 0, es x n → g ⇒ 1 + x − e ≤ g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLimNearOne
import lib.ExpMono

namespace LibExpLimBound
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibExpBound LibCsSnLim
  LibExpLimNearOne LibExpMono

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem lim_ge {a : Nat → R} {A c : R} (hc : ∀ n, le K P c (a n)) (ha : SConv K P (kSp K P) a A) :
    ∀ e, PosE K P e → le K P (sub K c e) A := fun e he => by
  obtain ⟨N, hN⟩ := ha e he
  have t : P.nn (sub K e (sub K (a N) A)) := (hN N (Nat.le_refl N)).1
  have u := P.nn_add _ _ t (hc N)
  show P.nn (sub K A (sub K c e))
  rw [show sub K A (sub K c e) = K.add (sub K e (sub K (a N) A)) (sub K (a N) c) by unfold sub; lib_ring]
  exact u

include h10 in
/-- **The exponential limit is bounded by 3** (up to e). -/
theorem exp_lim_bound {x g : R} (hx : Close K P K.one x K.zero) (hg : SConv K P (kSp K P) (fun n => es K P F x n) g) :
    ∀ e, PosE K P e → Close K P (K.add (K.add K.one (two K)) e) g K.zero :=
  lim_close K P F (fun n => es_bound K P F h10 hx n) hg (sconv_const K P K.zero)

include h10 in
/-- **The exponential limit is bounded by 4.** -/
theorem exp_lim_bound4 {x g : R} (hx : Close K P K.one x K.zero) (hg : SConv K P (kSp K P) (fun n => es K P F x n) g) :
    Close K P (K.add (K.add K.one (two K)) K.one) g K.zero :=
  exp_lim_bound K P F h10 hx hg K.one ⟨LibOF.nn_one K P, h10⟩

include h10 in
/-- **1 + x ≤ g(x)** for x ≥ 0 (up to e). -/
theorem exp_lim_ge {x g : R} (hx : P.nn x) (hg : SConv K P (kSp K P) (fun n => es K P F x n) g) :
    ∀ e, PosE K P e → le K P (sub K (K.add K.one x) e) g :=
  lim_ge K P (a := fun n => es K P F x (n + 2)) (fun n => es_ge K P F h10 hx (Nat.le_add_left 2 n))
    (sconv_succ K P (sconv_succ K P hg))

end LibExpLimBound

#print axioms LibExpLimBound.lim_ge
#print axioms LibExpLimBound.exp_lim_bound
#print axioms LibExpLimBound.exp_lim_bound4
#print axioms LibExpLimBound.exp_lim_ge
