/-
  lib/IneqWrap.lean — T46 shared library (G1961): from 0 ≤ B − A to A ≤ B (for the inequality form "A <= B" of
  work/gen_cert.py, whose certificates prove 0 ≤ B − A).

    le_of_sub_nn     0 ≤ b + (−a) ⇒ a ≤ b
    pos_of_margin    0 ≤ (N + 1)·p − 1 ⇒ 0 ≤ p ∧ p ≠ 0   (G1962)
    sub_nn_of_le, le_scale    a ≤ b ⇒ 0 ≤ b − a;  x ≤ 1, c ≥ 0 ⇒ 0 ≤ c − c·x   (G1966)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernInterval

namespace LibIneqWrap
open DetChain LibRing YMChain

theorem le_of_sub_nn {R : Type} (K : CRing R) (O : ORing K) (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have e := O.add_le_add _ _ _ _ h (O.le_refl a)
  rw [show K.add K.zero a = a by lib_ring, show K.add (K.add b (K.neg a)) a = b by lib_ring] at e
  exact e

/-- **Strict positivity with a margin:** 0 ≤ (N + 1)·p − 1 ⇒ 0 ≤ p ∧ p ≠ 0. -/
theorem pos_of_margin {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (N : Nat) (p : R)
    (h : O.le K.zero (K.add (K.mul (castZ K (Int.ofNat (N + 1))) p) (castZ K (-1)))) : O.le K.zero p ∧ p ≠ K.zero := by
  have em : castZ K (-1) = K.neg K.one := by show K.neg (castN K 1) = _; show K.neg (K.add K.one K.zero) = _; lib_ring
  rw [em] at h
  have h1 := le_of_sub_nn K O _ _ h
  have h01 : O.le K.zero K.one := LibLCHeat.zero_le_one K O
  have hc : castZ K (Int.ofNat (N + 1)) = castN K (N + 1) := rfl
  rw [hc] at h1
  refine ⟨LibBernInterval.cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (LibBernInterval.castN_succ_ne K O h10 N)
    (O.le_trans _ _ _ h01 h1), fun hp => ?_⟩
  rw [hp, show K.mul (castN K (N + 1)) K.zero = K.zero by generalize castN K (N + 1) = c; lib_ring] at h1
  exact h10 (O.le_antisymm _ _ h1 h01)

theorem sub_nn_of_le {R : Type} (K : CRing R) (O : ORing K) (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have e := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  rw [show K.add a (K.neg a) = K.zero by lib_ring] at e
  exact e

/-- x ≤ 1, c ≥ 0 ⇒ 0 ≤ c − c·x -/
theorem le_scale {R : Type} (K : CRing R) (O : ORing K) (c x : R) (hc : O.le K.zero c) (hx : O.le x K.one) :
    O.le K.zero (K.add c (K.neg (K.mul c x))) := by
  have e := O.mul_le_mul_right _ _ _ hx hc
  rw [show K.mul x c = K.mul c x by lib_ring, show K.mul K.one c = c by lib_ring] at e
  exact sub_nn_of_le K O _ _ e

end LibIneqWrap

#print axioms LibIneqWrap.le_of_sub_nn
#print axioms LibIneqWrap.pos_of_margin
#print axioms LibIneqWrap.sub_nn_of_le
#print axioms LibIneqWrap.le_scale
