/-
  lib/EZChainBd.lean — T46 shared library: the Eilenberg–Zilber product of cycles is a cycle (agent1 SC S4e: the
  fundamental class of X × Y). Paired form: γ is a cycle when ⟨ψ, ∂γ⟩ = 0 for every ψ. For cycles γ (P-simplices)
  and γ' (Q-simplices), P + Q ≥ 1:  ⟨δθ, γ ×_EZ γ'⟩ = 0 for every θ.
    dsum_swap_zero   Σ_e Σ_e' c_e c'_e' X = 0 when Σ_e c_e X(e, e') = 0 for every e'
    pt_split, inner_split, outer_split   δθ pulled back by EZ splits into a- and b-faces (ez_tensor)
    a_part_zero, b_part_zero   the a-faces and the b-faces of δ⊗ pair to 0 with a product of cycles
    prod_cycle       ⟨δθ, γ ×_EZ γ'⟩ = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZChain
import lib.EZTensor

namespace LibEZChainBd
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibShufSign LibEZCobAux LibEZCob LibKunIso LibTensorCob
  LibEZTensor LibEZChain

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

theorem ev_eq_sum (f : List Nat → R) (γ : Chn R) : ev K f γ = sum (toSemi K) (fun e => K.mul e.2 (f e.1)) γ := rfl

/-- the a-faces: Σ_e Σ_e' c c' Aq(e, e') = 0 for a cycle γ. -/
theorem a_part_zero (P Q : Nat) (θ : List Nat → R) (γ γ' : Chn R) (hγ : ∀ ψ : List Nat → R, ev K ψ (bdc K P γ) = K.zero) :
    sum (toSemi K) (fun e => sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Aq K (ezF K pr θ) P Q e.1 e'.1)) γ') γ = K.zero := by
  refine Eq.trans (sum_swap (toSemi K) _ γ' γ) ?_
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e' => ?_) γ') (sum_zero (toSemi K) γ')
  cases P with
  | zero =>
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e => ?_) γ) (sum_zero (toSemi K) γ)
    show K.mul (K.mul e.2 e'.2) K.zero = K.zero; lib_ring
  | succ p =>
    have h := hγ (fun a => ezp K pr p Q θ a e'.1)
    rw [ev_bd] at h
    have e1 : sum (toSemi K) (fun e => K.mul (K.mul e.2 e'.2) (Aq K (ezF K pr θ) (p + 1) Q e.1 e'.1)) γ
        = K.mul e'.2 (ev K (cob K (p + 1) (fun a => ezp K pr p Q θ a e'.1)) γ) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) e'.2 _ γ).symm
      exact sum_ext (toSemi K) _ _ (fun e => by
        show K.mul (K.mul e.2 e'.2) (cob K (p + 1) (fun a => ezp K pr p Q θ a e'.1) e.1)
          = K.mul e'.2 (K.mul e.2 (cob K (p + 1) (fun a => ezp K pr p Q θ a e'.1) e.1))
        lib_ring) γ
    rw [e1, h]; lib_ring

/-- the b-faces: Σ_e Σ_e' c c' Bq(e, e') = 0 for a cycle γ'. -/
theorem b_part_zero (P Q : Nat) (θ : List Nat → R) (γ γ' : Chn R) (hγ' : ∀ ψ : List Nat → R, ev K ψ (bdc K Q γ') = K.zero) :
    sum (toSemi K) (fun e => sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Bq K (ezF K pr θ) P Q e.1 e'.1)) γ') γ = K.zero := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e => ?_) γ) (sum_zero (toSemi K) γ)
  cases Q with
  | zero =>
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e' => ?_) γ') (sum_zero (toSemi K) γ')
    show K.mul (K.mul e.2 e'.2) K.zero = K.zero; lib_ring
  | succ q =>
    have h := hγ' (fun b => ezp K pr P q θ e.1 b)
    rw [ev_bd] at h
    have e1 : sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Bq K (ezF K pr θ) P (q + 1) e.1 e'.1)) γ'
        = K.mul (K.mul e.2 (sg K P)) (ev K (cob K (q + 1) (fun b => ezp K pr P q θ e.1 b)) γ') := by
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ γ').symm
      exact sum_ext (toSemi K) _ _ (fun e' => by
        show K.mul (K.mul e.2 e'.2) (K.mul (sg K P) (cob K (q + 1) (fun b => ezp K pr P q θ e.1 b) e'.1))
          = K.mul (K.mul e.2 (sg K P)) (K.mul e'.2 (cob K (q + 1) (fun b => ezp K pr P q θ e.1 b) e'.1))
        lib_ring) γ'
    rw [e1, h]; lib_ring

theorem pt_split (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (c : R) (a0 b0 : List Nat)
    (ha : a0.length = P + 1) (hb : b0.length = Q + 1) :
    K.mul c (ezp K pr P Q (cob K (P + Q) θ) a0 b0)
      = (toSemi K).add (K.mul c (Aq K (ezF K pr θ) P Q a0 b0)) (K.mul c (Bq K (ezF K pr θ) P Q a0 b0)) := by
  cases a0 with
  | nil => exact nomatch ha
  | cons x a =>
    cases b0 with
    | nil => exact nomatch hb
    | cons y b =>
      have hz := ez_tensor K pr P Q hPQ θ x a y b (Nat.succ.inj ha) (Nat.succ.inj hb)
      show K.mul c (ezF K pr (cob K (P + Q) θ) P Q (x :: a) (y :: b)) = _
      rw [hz]
      show K.mul c (K.add (Aq K (ezF K pr θ) P Q (x :: a) (y :: b)) (Bq K (ezF K pr θ) P Q (x :: a) (y :: b))) = _
      show _ = K.add _ _
      lib_ring

theorem inner_split (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (e : List Nat × R) (he : e.1.length = P + 1) :
    ∀ γ1 : Chn R, AllN Q γ1 → sum (toSemi K)
        (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cob K (P + Q) θ) e.1 e'.1)) γ1
      = (toSemi K).add (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Aq K (ezF K pr θ) P Q e.1 e'.1)) γ1)
          (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Bq K (ezF K pr θ) P Q e.1 e'.1)) γ1)
  | [], _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | e' :: γ1, h1 => by
    show K.add (K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cob K (P + Q) θ) e.1 e'.1)) _
      = K.add (K.add (K.mul (K.mul e.2 e'.2) (Aq K (ezF K pr θ) P Q e.1 e'.1)) _)
          (K.add (K.mul (K.mul e.2 e'.2) (Bq K (ezF K pr θ) P Q e.1 e'.1)) _)
    rw [pt_split K pr P Q hPQ θ _ e.1 e'.1 he h1.1, inner_split P Q hPQ θ e he γ1 h1.2]
    show K.add (K.add _ _) (K.add _ _) = _
    lib_ring

theorem outer_split (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (γ' : Chn R) (hn' : AllN Q γ') :
    ∀ γ : Chn R, AllN P γ → sum (toSemi K) (fun e => sum (toSemi K)
        (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cob K (P + Q) θ) e.1 e'.1)) γ') γ
      = (toSemi K).add (sum (toSemi K) (fun e => sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Aq K (ezF K pr θ) P Q e.1 e'.1)) γ') γ)
          (sum (toSemi K) (fun e => sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Bq K (ezF K pr θ) P Q e.1 e'.1)) γ') γ)
  | [], _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | e :: γ, h => by
    show K.add (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cob K (P + Q) θ) e.1 e'.1)) γ')
        (sum (toSemi K) (fun e => sum (toSemi K)
        (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cob K (P + Q) θ) e.1 e'.1)) γ') γ)
      = K.add (K.add (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Aq K (ezF K pr θ) P Q e.1 e'.1)) γ') _)
          (K.add (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (Bq K (ezF K pr θ) P Q e.1 e'.1)) γ') _)
    rw [inner_split K pr P Q hPQ θ e h.1 γ' hn', outer_split P Q hPQ θ γ' hn' γ h.2]
    show K.add (K.add _ _) (K.add _ _) = _
    lib_ring

/-- **the EZ product of cycles is a cycle.** -/
theorem prod_cycle (P Q : Nat) (hPQ : 1 ≤ P + Q) (θ : List Nat → R) (γ γ' : Chn R)
    (hn : AllN P γ) (hn' : AllN Q γ')
    (hγ : ∀ ψ : List Nat → R, ev K ψ (bdc K P γ) = K.zero) (hγ' : ∀ ψ : List Nat → R, ev K ψ (bdc K Q γ') = K.zero) :
    ev K (cob K (P + Q) θ) (ezc K pr P Q γ γ') = K.zero := by
  rw [ev_ezc, outer_split K pr P Q hPQ θ γ' hn' γ hn, a_part_zero K pr P Q θ γ γ' hγ, b_part_zero K pr P Q θ γ γ' hγ']
  show K.add K.zero K.zero = K.zero
  lib_ring

end LibEZChainBd

#print axioms LibEZChainBd.a_part_zero
#print axioms LibEZChainBd.b_part_zero
#print axioms LibEZChainBd.pt_split
#print axioms LibEZChainBd.inner_split
#print axioms LibEZChainBd.outer_split
#print axioms LibEZChainBd.prod_cycle
#print axioms LibEZChainBd.ev_eq_sum
