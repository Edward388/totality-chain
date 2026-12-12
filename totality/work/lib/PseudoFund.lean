/-
  lib/PseudoFund.lean — T46 shared library: cancelling chains and fundamental cycles of oriented pseudomanifolds
  (agent1 SC S4c). A list of (simplex, coefficient) cancels when it is built from pairs (s, c), (s, −c) by
  adjacent swaps; for an oriented closed pseudomanifold every (d−1)-face occurs twice with opposite signs in ∂[X].
    Canc            nil | pair (s, c) (s, −c) | zero (s, 0) | swap of two adjacent entries
    ev_canc         Canc δ ⇒ ⟨ψ, δ⟩ = 0 for every ψ
    fund_cycle      Canc (∂_d γ) ⇒ γ is a cycle (paired form)
    canc_app        Canc δ ∧ Canc δ' ⇒ Canc (δ ++ δ')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCap

namespace LibPseudoFund
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap

variable {R : Type} (K : CRing R)

inductive Canc : Chn R → Prop
  | nil : Canc []
  | pair (s : List Nat) (c : R) (l : Chn R) : Canc l → Canc ((s, c) :: (s, K.neg c) :: l)
  | zero (s : List Nat) (l : Chn R) : Canc l → Canc ((s, K.zero) :: l)
  | swap (l1 : Chn R) (a b : List Nat × R) (l2 : Chn R) : Canc (l1 ++ a :: b :: l2) → Canc (l1 ++ b :: a :: l2)

theorem ev_swap (ψ : List Nat → R) (l1 : Chn R) (a b : List Nat × R) (l2 : Chn R) :
    ev K ψ (l1 ++ b :: a :: l2) = ev K ψ (l1 ++ a :: b :: l2) := by
  rw [ev_app, ev_app, ev_cons, ev_cons, ev_cons, ev_cons]; lib_ring

theorem ev_canc (ψ : List Nat → R) {δ : Chn R} (h : Canc K δ) : ev K ψ δ = K.zero := by
  induction h with
  | nil => rfl
  | pair s c l _ ih =>
    rw [ev_cons, ev_cons, ih]
    show K.add (K.mul c (ψ s)) (K.add (K.mul (K.neg c) (ψ s)) K.zero) = K.zero; lib_ring
  | zero s l _ ih =>
    rw [ev_cons, ih]; show K.add (K.mul K.zero (ψ s)) K.zero = K.zero; lib_ring
  | swap l1 a b l2 _ ih => rw [ev_swap, ih]

/-- **Fundamental cycle**: a chain whose boundary cancels is a cycle. -/
theorem fund_cycle (d : Nat) (γ : Chn R) (h : Canc K (bdc K d γ)) (ψ : List Nat → R) :
    ev K ψ (bdc K d γ) = K.zero := ev_canc K ψ h

theorem app_assoc' {α : Type} : ∀ (l m n : List α), l ++ m ++ n = l ++ (m ++ n)
  | [], _, _ => rfl
  | x :: l, m, n => congrArg (x :: ·) (app_assoc' l m n)

theorem canc_app {δ δ' : Chn R} (h : Canc K δ) (h' : Canc K δ') : Canc K (δ ++ δ') := by
  induction h with
  | nil => exact h'
  | pair s c l _ ih => exact Canc.pair s c (l ++ δ') ih
  | zero s l _ ih => exact Canc.zero s (l ++ δ') ih
  | swap l1 a b l2 _ ih =>
    rw [app_assoc']
    have ih' : Canc K (l1 ++ (a :: b :: (l2 ++ δ'))) := Eq.mp (congrArg (Canc K) (app_assoc' l1 (a :: b :: l2) δ')) ih
    exact Canc.swap l1 a b (l2 ++ δ') ih'

end LibPseudoFund

#print axioms LibPseudoFund.ev_canc
#print axioms LibPseudoFund.fund_cycle
#print axioms LibPseudoFund.canc_app
