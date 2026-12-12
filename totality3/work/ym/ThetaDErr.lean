/-
  ym/ThetaDErr — T45, G78m route (f), part 5d: tools for the ε-part of the box error.
    altT_D      alternating tails over the dual numbers, componentwise
    altT_crude  0 ≤ h(m+i) ≤ H (i < n)  ⇒  |A_{m,n}(h)| ≤ n H
    snd_prod    ε-part of E · (−2 σ A) for real 2, σ:  −2σ (E₁ A₂ + E₂ A₁)
    cN_le       a ≤ b ⇒ cN a ≤ cN b
  Lean 4 core only, no axioms.
-/
import ym.ThetaDeriv

namespace ThetaDErr

open YMChain LinkIntegral SU2Char ThetaDup3 DualNum

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem altT_D (g : Nat → R × R) : ∀ n m,
    altT (D K) g m n = (altT K (fun c => (g c).1) m n, altT K (fun c => (g c).2) m n)
  | 0, _ => rfl
  | n + 1, m => by
    show (D K).add (g m) ((D K).neg (altT (D K) g (m + 1) n)) = _
    rw [altT_D g n (m + 1)]
    rfl

/-- **crude alternating bound** -/
theorem altT_crude (h : Nat → R) (H : R) : ∀ n m, (∀ i, i < n → O.le K.zero (h (m + i)) ∧ O.le (h (m + i)) H) →
    O.le (K.neg (K.mul (cN K n) H)) (altT K h m n) ∧ O.le (altT K h m n) (K.mul (cN K n) H)
  | 0, _, _ => by
    show O.le (K.neg (K.mul K.zero H)) K.zero ∧ O.le K.zero (K.mul K.zero H)
    rw [show K.neg (K.mul K.zero H) = K.zero by lib_ring, show K.mul K.zero H = K.zero by lib_ring]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, m, hb => by
    have ih := altT_crude h H n (m + 1) (fun i hi => by
      rw [show m + 1 + i = m + (i + 1) by lib_nat]; exact hb (i + 1) (Nat.succ_lt_succ hi))
    have h0 := hb 0 (Nat.zero_lt_succ n)
    rw [Nat.add_zero] at h0
    show O.le (K.neg (K.mul (K.add K.one (cN K n)) H)) (K.add (h m) (K.neg (altT K h (m + 1) n)))
      ∧ O.le (K.add (h m) (K.neg (altT K h (m + 1) n))) (K.mul (K.add K.one (cN K n)) H)
    generalize altT K h (m + 1) n = A at ih ⊢
    generalize cN K n = C at ih ⊢
    generalize h m = x at h0 ⊢
    constructor
    · have n1 := Signed.neg_le_neg K O _ _ ih.2
      have s := O.add_le_add _ _ _ _ h0.1 n1
      rw [K.zero_add] at s
      apply O.le_trans _ _ _ _ s
      apply ThetaLow.le_of_sub K O
      rw [show K.add (K.neg (K.mul C H)) (K.neg (K.neg (K.mul (K.add K.one C) H))) = H by lib_ring]
      exact O.le_trans _ _ _ h0.1 h0.2
    · have n2 := Signed.neg_le_neg K O _ _ ih.1
      rw [AltDiff.neg_neg'] at n2
      have s := O.add_le_add _ _ _ _ h0.2 n2
      rw [show K.add H (K.mul C H) = K.mul (K.add K.one C) H by lib_ring] at s
      exact s

/-- ε-part of E · (−2σA) with real 2 and σ -/
theorem snd_prod (e1 e2 t s a1 a2 : R) :
    ((D K).mul (e1, e2) ((D K).neg ((D K).mul (t, K.zero) ((D K).mul (s, K.zero) (a1, a2))))).2
      = K.neg (K.mul t (K.mul s (K.add (K.mul e1 a2) (K.mul e2 a1)))) := by
  show K.add (K.mul e1 (K.neg (K.add (K.mul t (K.add (K.mul s a2) (K.mul K.zero a1))) (K.mul K.zero (K.mul s a1)))))
      (K.mul e2 (K.neg (K.mul t (K.mul s a1)))) = _
  lib_ring

theorem cN_le (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) : O.le (cN K a) (cN K b) := by
  match ThetaDup2.le_ex a b h with
  | ⟨k, hk⟩ =>
    rw [hk, cN_add]
    have := O.add_le_add _ _ _ _ (O.le_refl (cN K a)) (SU2CharExp.cN_nn K O h1 k)
    rw [DetChain.add_zero'] at this
    exact this

end ThetaDErr

#print axioms ThetaDErr.altT_D
#print axioms ThetaDErr.altT_crude
#print axioms ThetaDErr.snd_prod
#print axioms ThetaDErr.cN_le
