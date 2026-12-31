/-
  lib/ORingAbs.lean — T46 shared library, cycle 172: YMChain.AbsLaws ⇒ LibTM.Abs (Taylor models in the ORing context).

    abs_neg_one      |−1| = 1   (1 ≠ 0)
    abs_neg          |−x| = |x|
    absOf A h10      LibTM.Abs K (posOf O)     (x ≤ |x|, −x ≤ |x|)
    total_O          totality of posOf O (LibTM's htot)
  So LibTM's ev_bound, rep_mul, rep_trunc, LibTMB.rep_bracket are available in the ORing + AbsLaws context of agent1·agent3.
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge
import lib.TaylorModel

namespace LibORAbs
open DetChain LibRing LibCS LibGron LibCauchy

variable {R : Type} (K : CRing R) (O : YMChain.ORing K) (A : YMChain.AbsLaws K O)

theorem total_O (x : R) : (LibORB.posOf K O).nn x ∨ (LibORB.posOf K O).nn (K.neg x) := by
  cases O.le_total K.zero x with
  | inl h => exact Or.inl h
  | inr h =>
    right
    have := LibORB.zero_le_sub K O h
    show O.le K.zero (K.neg x)
    rw [show K.add K.zero (K.neg x) = K.neg x by lib_ring] at this; exact this

theorem abs_neg_one (h10 : K.one ≠ K.zero) : A.abs (K.neg K.one) = K.one := by
  have h1 : A.abs K.one = K.one := A.abs_of_nonneg _ (by
    have := A.mul_self_nonneg K.one; rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this)
  have hsq : K.mul (A.abs (K.neg K.one)) (A.abs (K.neg K.one)) = K.one := by
    rw [← A.abs_mul, show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, h1]
  -- a ≥ 0, a² = 1 ⇒ (a − 1)(a + 1) = 0, a + 1 ≥ 1 ≠ 0 ⇒ a = 1
  have ha := A.abs_nonneg (K.neg K.one)
  generalize A.abs (K.neg K.one) = a at hsq ha ⊢
  have hpos : K.add a K.one ≠ K.zero := by
    intro e
    have h01 : O.le K.zero K.one := by
      have := A.mul_self_nonneg K.one; rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this
    have h10' : O.le K.one K.zero := by
      have := O.add_le_add K.zero a K.one K.one ha (O.le_refl _)
      rw [show K.add K.zero K.one = K.one by lib_ring, e] at this; exact this
    exact h10 (O.le_antisymm _ _ h10' h01)
  have e : K.mul (K.add a (K.neg K.one)) (K.add a K.one) = K.mul K.zero (K.add a K.one) := by
    rw [show K.mul (K.add a (K.neg K.one)) (K.add a K.one) = K.add (K.mul a a) (K.neg K.one) by lib_ring, hsq]; lib_ring
  have := A.mul_right_cancel _ _ _ hpos e
  calc a = K.add (K.add a (K.neg K.one)) K.one := by lib_ring
    _ = K.add K.zero K.one := by rw [this]
    _ = K.one := by lib_ring

theorem abs_neg (h10 : K.one ≠ K.zero) (x : R) : A.abs (K.neg x) = A.abs x := by
  rw [show K.neg x = K.mul (K.neg K.one) x by lib_ring, A.abs_mul, abs_neg_one K O A h10]; lib_ring

/-- **AbsLaws ⇒ LibTM.Abs.** -/
def absOf (h10 : K.one ≠ K.zero) : LibTM.Abs K (LibORB.posOf K O) where
  ab := A.abs
  nn_ab := A.abs_nonneg
  close_ab x := by
    apply LibTM.fold_close K (LibORB.posOf K O)
    · -- |x| − x ≥ 0
      show O.le K.zero (K.add (A.abs x) (K.neg x))
      cases O.le_total K.zero x with
      | inl h => rw [A.abs_of_nonneg x h, show K.add x (K.neg x) = K.zero by lib_ring]; exact O.le_refl _
      | inr h =>
        -- x ≤ 0: |x| = −x
        have hn : O.le K.zero (K.neg x) := by
          have := LibORB.zero_le_sub K O h; rw [show K.add K.zero (K.neg x) = K.neg x by lib_ring] at this; exact this
        rw [← abs_neg K O A h10 x, A.abs_of_nonneg _ hn]
        have := O.add_le_add _ _ _ _ hn hn
        rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    · show O.le K.zero (K.add (A.abs x) x)
      cases O.le_total K.zero x with
      | inl h =>
        rw [A.abs_of_nonneg x h]
        have := O.add_le_add _ _ _ _ h h
        rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
      | inr h =>
        have hn : O.le K.zero (K.neg x) := by
          have := LibORB.zero_le_sub K O h; rw [show K.add K.zero (K.neg x) = K.neg x by lib_ring] at this; exact this
        rw [← abs_neg K O A h10 x, A.abs_of_nonneg _ hn, show K.add (K.neg x) x = K.zero by lib_ring]; exact O.le_refl _

end LibORAbs

#print axioms LibORAbs.abs_neg_one
#print axioms LibORAbs.abs_neg
#print axioms LibORAbs.absOf

#print axioms LibORAbs.total_O
