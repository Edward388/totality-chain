/-
  lib/BernSub.lean — T46 shared library (G1875): Bernstein checks with automatic bisection.
  subOK a r k L q: the check on [L/q, (L+1)/q] passes, or (k > 0 and) both halves [2L/2q, (2L+1)/2q], [(2L+1)/2q, (2L+2)/2q]
  pass at depth k − 1. Soundness covers the interval by the order (le_total on 2qx vs 2L + 1), no floor needed.

    or_true        (b || c) = true ⇒ b = true ∨ c = true
    sub_sound      subOK a r k L (q+1) ⇒ L ≤ (q+1)x ≤ L + 1 ⇒ 0 ≤ Σ a_i x^i
    sub_unit       subOK a r k 0 1 ⇒ 0 ≤ x ≤ 1 ⇒ 0 ≤ Σ a_i x^i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernInterval

namespace LibBernSub
open DetChain LibRing YMChain LibBernCheck LibBernInterval

def subOK (a : List Int) (r : Nat) : Nat → Int → Nat → Bool
  | 0, L, q => allNN (elevN r (bern (ivl a (Int.ofNat q) L 1)))
  | k + 1, L, q => allNN (elevN r (bern (ivl a (Int.ofNat q) L 1))) ||
      (subOK a r k (2 * L) (2 * q) && subOK a r k (2 * L + 1) (2 * q))

theorem or_true {b c : Bool} (h : (b || c) = true) : b = true ∨ c = true := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem and_true' {b c : Bool} (h : (b && c) = true) : b = true ∧ c = true := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

theorem dbl (y : R) (h : O.le K.zero y) : O.le K.zero (K.add y y) := by
  have e := O.add_le_add _ _ _ _ h h
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at e; exact e

include h10 in
/-- **Bisection soundness.** -/
theorem sub_sound (a : List Int) (r : Nat) : ∀ (k : Nat) (L : Int) (qn : Nat), subOK a r k L (qn + 1) = true → ∀ x : R,
    O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))) →
    O.le K.zero (K.add (K.add (castZ K L) (castN K 1)) (K.neg (K.mul (castN K (qn + 1)) x))) →
    O.le K.zero (pev K a x)
  | 0, L, qn, h, x, hlo, hhi => bern_ivl K O h10 a qn 0 L r h x hlo hhi
  | k + 1, L, qn, h, x, hlo, hhi => by
    cases or_true h with
    | inl h1 => exact bern_ivl K O h10 a qn 0 L r h1 x hlo hhi
    | inr h2 =>
      obtain ⟨hA, hB⟩ := and_true' h2
      have eq2 : 2 * (qn + 1) = (2 * qn + 1) + 1 := by lib_nat
      rw [eq2] at hA hB
      have eQ : castN K (2 * qn + 1 + 1) = K.add (castN K (qn + 1)) (castN K (qn + 1)) := by
        rw [← eq2, LibFrob.castN_mul K]; show K.mul (K.add K.one (K.add K.one K.zero)) _ = _
        generalize castN K (qn + 1) = c; lib_ring
      have eL2 : castZ K (2 * L) = K.add (castZ K L) (castZ K L) := by
        rw [LibCastZ.castZ_mul]; show K.mul (K.add K.one (K.add K.one K.zero)) _ = _
        generalize castZ K L = c; lib_ring
      have eL21 : castZ K (2 * L + 1) = K.add (K.add (castZ K L) (castZ K L)) (castN K 1) := by
        rw [LibCastZ.castZ_add, eL2]; rfl
      cases O.le_total (K.mul (castN K (2 * qn + 1 + 1)) x) (castZ K (2 * L + 1)) with
      | inl hle =>
        refine sub_sound a r k (2 * L) (2 * qn + 1) hA x ?_ ?_
        · rw [eQ, eL2]
          have d := dbl K O _ hlo
          rw [show K.add (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))) (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L)))
              = K.add (K.mul (K.add (castN K (qn + 1)) (castN K (qn + 1))) x) (K.neg (K.add (castZ K L) (castZ K L))) by
            generalize castN K (qn + 1) = c; generalize castZ K L = l; lib_ring] at d
          exact d
        · have e := O.add_le_add _ _ _ _ hle (O.le_refl (K.neg (K.mul (castN K (2 * qn + 1 + 1)) x)))
          rw [eL21, show K.add (K.mul (castN K (2 * qn + 1 + 1)) x) (K.neg (K.mul (castN K (2 * qn + 1 + 1)) x)) = K.zero by
            generalize K.mul (castN K (2 * qn + 1 + 1)) x = y; lib_ring] at e
          rw [eL2]; exact e
      | inr hge =>
        refine sub_sound a r k (2 * L + 1) (2 * qn + 1) hB x ?_ ?_
        · have e := O.add_le_add _ _ _ _ hge (O.le_refl (K.neg (castZ K (2 * L + 1))))
          rw [show K.add (castZ K (2 * L + 1)) (K.neg (castZ K (2 * L + 1))) = K.zero by
            generalize castZ K (2 * L + 1) = y; lib_ring] at e
          exact e
        · rw [eL21, eQ]
          have d := dbl K O _ hhi
          rw [show K.add (K.add (K.add (castZ K L) (castN K 1)) (K.neg (K.mul (castN K (qn + 1)) x)))
                (K.add (K.add (castZ K L) (castN K 1)) (K.neg (K.mul (castN K (qn + 1)) x)))
              = K.add (K.add (K.add (K.add (castZ K L) (castZ K L)) (castN K 1)) (castN K 1))
                (K.neg (K.mul (K.add (castN K (qn + 1)) (castN K (qn + 1))) x)) by
            generalize castN K (qn + 1) = c; generalize castZ K L = l; generalize castN K 1 = o; lib_ring] at d
          exact d

include h10 in
/-- **0 ≤ x ≤ 1 ⇒ 0 ≤ Σ a_i x^i** from the bisection check at depth k. -/
theorem sub_unit (a : List Int) (r k : Nat) (h : subOK a r k 0 1 = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (pev K a x) := by
  refine sub_sound K O h10 a r k 0 0 h x ?_ ?_
  · rw [show K.add (K.mul (castN K (0 + 1)) x) (K.neg (castZ K 0)) = x by
      show K.add (K.mul (K.add K.one K.zero) x) (K.neg K.zero) = x; lib_ring]; exact hx
  · rw [show K.add (K.add (castZ K 0) (castN K 1)) (K.neg (K.mul (castN K (0 + 1)) x)) = K.add K.one (K.neg x) by
      show K.add (K.add K.zero (K.add K.one K.zero)) (K.neg (K.mul (K.add K.one K.zero) x)) = _; lib_ring]; exact hx1

/-- Example: 16x² − 16x + 5 > 0 on [0, 1]: the check fails at depth 0 and passes at depth 1. -/
example : subOK [5, -16, 16] 0 0 0 1 = false := rfl
example : subOK [5, -16, 16] 0 1 0 1 = true := rfl

include h10 in
/-- **Example: 16x² − 16x + 5 ≥ 0 on [0, 1]** (bisection depth 1, one `rfl`). -/
theorem demo (x : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le K.zero (pev K [5, -16, 16] x) :=
  sub_unit K O h10 [5, -16, 16] 0 1 rfl x hx hx1

end LibBernSub

#print axioms LibBernSub.or_true
#print axioms LibBernSub.and_true'
#print axioms LibBernSub.dbl
#print axioms LibBernSub.sub_sound
#print axioms LibBernSub.sub_unit
#print axioms LibBernSub.demo
