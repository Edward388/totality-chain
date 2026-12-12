/-
  lib/ExpLimNearOne.lean — T46 shared library: the exponential limit is close to 1 near 0, up to any e > 0
  (ordered field, 1 ≠ 0).
    sconv_succ              a_n → A ⇒ a_{n+1} → A
    sconv_const             the constant sequence c converges to c
    exp_lim_near_one        |x| ≤ d ≤ 1, es x n → g ⇒ |g − 1| ≤ 3d + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpNearOne
import lib.CsSnLim

namespace LibExpLimNearOne
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpNearOne LibCsSnLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem sconv_succ {a : Nat → R} {A : R} (h : SConv K P (kSp K P) a A) :
    SConv K P (kSp K P) (fun n => a (n + 1)) A := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  exact ⟨N, fun n hn => hN (n + 1) (Nat.le_trans hn (Nat.le_succ n))⟩

theorem sconv_const (c : R) : SConv K P (kSp K P) (fun _ => c) c := fun _ he =>
  ⟨0, fun _ _ => close_refl K P he.1 c⟩

include h10 in
/-- **The exponential limit is close to 1 near 0.** -/
theorem exp_lim_near_one {x d g : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hg : SConv K P (kSp K P) (fun n => es K P F x n) g) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul d (K.add K.one (two K))) e) g K.one :=
  lim_close K P F (fun n => es_near_one K P F h10 hx hd1 n) (sconv_succ K P hg) (sconv_const K P K.one)

end LibExpLimNearOne

#print axioms LibExpLimNearOne.sconv_succ
#print axioms LibExpLimNearOne.sconv_const
#print axioms LibExpLimNearOne.exp_lim_near_one
