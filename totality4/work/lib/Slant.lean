/-
  lib/Slant.lean — T46 shared library: the slant product of a cochain on X × Y with a chain on Y (agent1 SC S4h: the
  action of a correspondence Γ on cohomology is a slant product with a fundamental class). For θ on X × Y and a
  chain γ' of Q-simplices of Y,  (θ / γ')(a) = Σ_(b,c') c' EZ^*_(P,Q)θ(a, b).
    ev_slant       ⟨θ / γ', γ⟩ = ⟨θ, γ ×_EZ γ'⟩
    slant_cross    (φ × ψ) / γ' = ⟨ψ, γ'⟩ φ          (φ normalized, on P-simplices)
    slant_cob      (δθ) / γ' = δ(θ / γ')             (γ' a cycle)
    sl_zero, slant_cocycle   slant with a cycle maps cocycles to cocycles (and, by slant_cob, coboundaries to coboundaries)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZChainBd

namespace LibSlant
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibShufPath LibAWEZ LibShufSign
  LibEZCobAux LibEZCob LibKunIso LibTensorCob LibEZTensor LibEZChain LibEZChainBd

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

/-- the slant product θ / γ'. -/
def sl (P Q : Nat) (θ : List Nat → R) (γ' : Chn R) : List Nat → R :=
  fun a => sum (toSemi K) (fun e' => K.mul e'.2 (ezp K pr P Q θ a e'.1)) γ'

/-- **⟨θ / γ', γ⟩ = ⟨θ, γ ×_EZ γ'⟩.** -/
theorem ev_slant (P Q : Nat) (θ : List Nat → R) (γ' : Chn R) (γ : Chn R) :
    ev K (sl K pr P Q θ γ') γ = ev K θ (ezc K pr P Q γ γ') := by
  rw [ev_ezc]
  exact sum_ext (toSemi K) _ _ (fun e => by
    show K.mul e.2 (sum (toSemi K) (fun e' => K.mul e'.2 (ezp K pr P Q θ e.1 e'.1)) γ') = _
    refine Eq.trans (mul_sum (toSemi K) e.2 _ γ') ?_
    exact sum_ext (toSemi K) _ _ (fun e' => by
      show K.mul e.2 (K.mul e'.2 (ezp K pr P Q θ e.1 e'.1)) = K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)
      lib_ring) γ') γ

variable (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 hp2 in
/-- **(φ × ψ) / γ' = ⟨ψ, γ'⟩ φ.** -/
theorem slant_cross (P Q : Nat) (φ ψ : List Nat → R) (hφ : Normal K φ) (a : List Nat) (ha : a.length = P + 1) :
    ∀ γ' : Chn R, AllN Q γ' → sl K pr P Q (cross K p1 p2 P φ ψ) γ' a = K.mul (ev K ψ γ') (φ a)
  | [], _ => by show K.zero = K.mul K.zero (φ a); lib_ring
  | e' :: γ', h => by
    show K.add (K.mul e'.2 (ezp K pr P Q (cross K p1 p2 P φ ψ) a e'.1)) (sl K pr P Q (cross K p1 p2 P φ ψ) γ' a)
      = K.mul (K.add (K.mul e'.2 (ψ e'.1)) (ev K ψ γ')) (φ a)
    rw [ezp_cross K pr p1 p2 hp1 hp2 P Q φ ψ hφ a e'.1 ha h.1, slant_cross P Q φ ψ hφ a ha γ' h.2]
    lib_ring

/-- the b-faces summed against a cycle vanish. -/
theorem bq_cycle (P Q : Nat) (θ : List Nat → R) (a : List Nat) (γ' : Chn R)
    (hc : ∀ f : List Nat → R, ev K f (bdc K Q γ') = K.zero) :
    sum (toSemi K) (fun e' => K.mul e'.2 (Bq K (ezF K pr θ) P Q a e'.1)) γ' = K.zero := by
  cases Q with
  | zero =>
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e' => ?_) γ') (sum_zero (toSemi K) γ')
    show K.mul e'.2 K.zero = K.zero; lib_ring
  | succ q =>
    have h := hc (fun b => ezp K pr P q θ a b)
    rw [ev_bd] at h
    have e1 : sum (toSemi K) (fun e' => K.mul e'.2 (Bq K (ezF K pr θ) P (q + 1) a e'.1)) γ'
        = K.mul (sg K P) (ev K (cob K (q + 1) (fun b => ezp K pr P q θ a b)) γ') := by
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ γ').symm
      exact sum_ext (toSemi K) _ _ (fun e' => by
        show K.mul e'.2 (K.mul (sg K P) (cob K (q + 1) (fun b => ezp K pr P q θ a b) e'.1))
          = K.mul (sg K P) (K.mul e'.2 (cob K (q + 1) (fun b => ezp K pr P q θ a b) e'.1))
        lib_ring) γ'
    rw [e1, h]; lib_ring

/-- **(δθ) / γ' = δ(θ / γ') for a cycle γ'.** -/
theorem slant_cob (P Q : Nat) (θ : List Nat → R) (γ' : Chn R) (hn' : AllN Q γ')
    (hc : ∀ f : List Nat → R, ev K f (bdc K Q γ') = K.zero) (a : List Nat) (ha : a.length = P + 2) :
    sl K pr (P + 1) Q (cob K (P + 1 + Q) θ) γ' a = cob K (P + 1) (sl K pr P Q θ γ') a := by
  cases a with
  | nil => exact nomatch ha
  | cons x a' =>
    have split : ∀ γ1 : Chn R, AllN Q γ1 →
        sl K pr (P + 1) Q (cob K (P + 1 + Q) θ) γ1 (x :: a')
          = K.add (sum (toSemi K) (fun e' => K.mul e'.2 (Aq K (ezF K pr θ) (P + 1) Q (x :: a') e'.1)) γ1)
              (sum (toSemi K) (fun e' => K.mul e'.2 (Bq K (ezF K pr θ) (P + 1) Q (x :: a') e'.1)) γ1) := by
      intro γ1 h1
      induction γ1 with
      | nil => show K.zero = K.add K.zero K.zero; lib_ring
      | cons e' γ1 ih =>
        show K.add (K.mul e'.2 (ezp K pr (P + 1) Q (cob K (P + 1 + Q) θ) (x :: a') e'.1))
            (sl K pr (P + 1) Q (cob K (P + 1 + Q) θ) γ1 (x :: a'))
          = K.add (K.add (K.mul e'.2 (Aq K (ezF K pr θ) (P + 1) Q (x :: a') e'.1)) _)
              (K.add (K.mul e'.2 (Bq K (ezF K pr θ) (P + 1) Q (x :: a') e'.1)) _)
        rw [ih h1.2]
        have hl := h1.1
        cases hb : e'.1 with
        | nil => rw [hb] at hl; exact nomatch hl
        | cons y b =>
          rw [hb] at hl
          have hz := ez_tensor K pr (P + 1) Q (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le P)) (Nat.le_add_right (P + 1) Q)) θ x a' y b
            (Nat.succ.inj ha) (Nat.succ.inj hl)
          have hz' : ezp K pr (P + 1) Q (cob K (P + 1 + Q) θ) (x :: a') (y :: b)
              = K.add (Aq K (ezF K pr θ) (P + 1) Q (x :: a') (y :: b)) (Bq K (ezF K pr θ) (P + 1) Q (x :: a') (y :: b)) := hz
          rw [hz']
          show K.add (K.mul e'.2 (K.add _ _)) (K.add _ _) = K.add (K.add _ _) (K.add _ _)
          lib_ring
    rw [split γ' hn', bq_cycle K pr (P + 1) Q θ (x :: a') γ' hc]
    show K.add (sum (toSemi K) (fun e' => K.mul e'.2
        (sum (toSemi K) (fun i => K.mul (sg K i) (ezF K pr θ P Q (del (x :: a') i) e'.1)) (rng (P + 2)))) γ') K.zero
      = sum (toSemi K) (fun i => K.mul (sg K i)
          (sum (toSemi K) (fun e' => K.mul e'.2 (ezp K pr P Q θ (del (x :: a') i) e'.1)) γ')) (rng (P + 2))
    refine Eq.trans (by lib_ring : K.add (sum (toSemi K) (fun e' => K.mul e'.2
        (sum (toSemi K) (fun i => K.mul (sg K i) (ezF K pr θ P Q (del (x :: a') i) e'.1)) (rng (P + 2)))) γ') K.zero
      = sum (toSemi K) (fun e' => K.mul e'.2
        (sum (toSemi K) (fun i => K.mul (sg K i) (ezF K pr θ P Q (del (x :: a') i) e'.1)) (rng (P + 2)))) γ') ?_
    refine Eq.trans (sum_ext (toSemi K)
      (fun e' : List Nat × R => K.mul e'.2 (sum (toSemi K) (fun i => K.mul (sg K i) (ezF K pr θ P Q (del (x :: a') i) e'.1)) (rng (P + 2))))
      (fun e' => sum (toSemi K) (fun i => K.mul e'.2 (K.mul (sg K i) (ezF K pr θ P Q (del (x :: a') i) e'.1))) (rng (P + 2)))
      (fun e' => mul_sum (toSemi K) e'.2 _ _) γ') ?_
    refine Eq.trans (sum_swap (toSemi K) _ (rng (P + 2)) γ') ?_
    exact sum_ext (toSemi K) _ _ (fun i => by
      refine Eq.trans ?_ (mul_sum (toSemi K) (sg K i) _ γ').symm
      exact sum_ext (toSemi K) _ _ (fun e' => by
        show K.mul e'.2 (K.mul (sg K i) (ezp K pr P Q θ (del (x :: a') i) e'.1))
          = K.mul (sg K i) (K.mul e'.2 (ezp K pr P Q θ (del (x :: a') i) e'.1))
        lib_ring) γ') _

theorem sl_zero (P Q : Nat) (θ : List Nat → R) (hθ : ∀ σ, θ σ = K.zero) (γ' : Chn R) (a : List Nat) :
    sl K pr P Q θ γ' a = K.zero := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun e' => ?_) γ') (sum_zero (toSemi K) γ')
  show K.mul e'.2 (sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr a e'.1 w))) (sh (P + Q) P)) = K.zero
  rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun w => by
    show K.mul (ssg K w) (θ (walk pr a e'.1 w)) = K.zero
    rw [hθ]; lib_ring) _]
  have z : sum (toSemi K) (fun _ => K.zero) (sh (P + Q) P) = K.zero := sum_zero (toSemi K) (sh (P + Q) P)
  rw [z]
  lib_ring

/-- **slant with a cycle maps cocycles to cocycles.** -/
theorem slant_cocycle (P Q : Nat) (θ : List Nat → R) (hθ : ∀ σ, cob K (P + 1 + Q) θ σ = K.zero)
    (γ' : Chn R) (hn' : AllN Q γ') (hc : ∀ f : List Nat → R, ev K f (bdc K Q γ') = K.zero)
    (a : List Nat) (ha : a.length = P + 2) : cob K (P + 1) (sl K pr P Q θ γ') a = K.zero :=
  (slant_cob K pr P Q θ γ' hn' hc a ha).symm.trans (sl_zero K pr (P + 1) Q _ hθ γ' a)

end LibSlant

#print axioms LibSlant.ev_slant
#print axioms LibSlant.slant_cross
#print axioms LibSlant.bq_cycle
#print axioms LibSlant.slant_cob
#print axioms LibSlant.sl_zero
#print axioms LibSlant.slant_cocycle
