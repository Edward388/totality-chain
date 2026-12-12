/-
  lib/UCauchyConv.lean — T46 shared library: uniformly Cauchy + pointwise limit ⇒ uniform limit
  (functions into an ordered field, 1 ≠ 0 not needed).
    UCauchy fs Q            ∀ e > 0 ∃ N, ∀ x ∈ Q, ∀ a b ≥ N: |f_a(x) − f_b(x)| ≤ e
    ucauchy_uconv           UCauchy on all of α and f_n(x) → g(x) for every x ⇒ f_n → g uniformly (UnifLim.UConv)
    ucauchy_cont            moreover every f_n continuous ⇒ g continuous
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UnifLim

namespace LibUCauchyConv
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUnifLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type} (S : ESp K P α)

def UCauchy (fs : Nat → α → R) (Q : α → Prop) : Prop :=
  ∀ e, PosE K P e → ∃ N, ∀ x, Q x → ∀ a b, N ≤ a → N ≤ b → Close K P e (fs a x) (fs b x)

include F in
/-- **Uniformly Cauchy with pointwise limits converges uniformly.** -/
theorem ucauchy_uconv (fs : Nat → α → R) (g : α → R) (hu : UCauchy K P fs (fun _ => True))
    (hp : ∀ x, SConv K P (kSp K P) (fun n => fs n x) (g x)) : UConv K P fs g := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := hu _ hh
  refine ⟨N, fun n hn x => ?_⟩
  obtain ⟨M, hM⟩ := hp x _ hh
  have c1 := hN x trivial n (N + M) hn (Nat.le_add_right N M)
  have c2 : Close K P (half K P F e) (fs (N + M) x) (g x) := hM (N + M) (Nat.le_add_left M N)
  have c := close_tri K P c1 c2
  rw [half_add K P F he] at c
  exact c

include F in
/-- **The limit of a uniformly Cauchy sequence of continuous functions is continuous.** -/
theorem ucauchy_cont (fs : Nat → α → R) (g : α → R) (hc : ∀ n, CtsED K P S (kSp K P) (fs n))
    (hu : UCauchy K P fs (fun _ => True)) (hp : ∀ x, SConv K P (kSp K P) (fun n => fs n x) (g x)) :
    CtsED K P S (kSp K P) g :=
  unif_cont K P F S fs g hc (ucauchy_uconv K P F fs g hu hp)

end LibUCauchyConv

#print axioms LibUCauchyConv.ucauchy_uconv
#print axioms LibUCauchyConv.ucauchy_cont
