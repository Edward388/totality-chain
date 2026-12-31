/-
  lib/MaclaurinNN.lean — T46 shared library: Maclaurin's inequalities for nonnegative entries (zeros allowed).

    esym_zero_next   x_i ≥ 0, e_k = 0 ⇒ e_{k+1} = 0
    maclaurin_nn     x_i ≥ 0 (any n), a_k = k!(n−k)! e_k:  a_0·a_{k+1}^k ≤ a_k^{k+1}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MaclaurinAll
import lib.EsymE1
import lib.NatSub

namespace LibMaclaurinNN
open DetChain LibRing YMChain LibPascalLC LibNewton LibNewtonRev LibMaclaurinN LibEsymTP2 LibEsymE1 LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem esym_zero_next (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat)
    (hk : esym K l k = K.zero) : esym K l (k + 1) = K.zero := by
  have h := e1_ek_all K O l hx k
  rw [hk] at h
  have h0 : O.le (K.mul (castN K (k + 1)) (esym K l (k + 1))) K.zero := congr_le K O rfl (by lib_ring) h
  have hnn : O.le K.zero (K.mul (castN K (k + 1)) (esym K l (k + 1))) :=
    O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (esym_nn K O l hx _)
  have hz := O.le_antisymm _ _ h0 hnn
  exact O.pos_mul_eq_zero _ _ (LibLCHeat.castN_nonneg K O _) (LibNewtonK2.castN_succ_ne_zero K O h10 k) hz

/-- Power chain for a nonnegative log-concave sequence whose zeros propagate upward. -/
theorem lc_pow_nn (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (a : Nat → R) (N : Nat)
    (hnn : ∀ k, O.le K.zero (a k)) (hz : ∀ k, a k = K.zero → a (k + 1) = K.zero)
    (hlc : ∀ k, k + 2 ≤ N → O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, k + 1 ≤ N → O.le (K.mul (a 0) (pw K (a (k + 1)) k)) (pw K (a k) (k + 1))
  | 0, _ => congr_le K O (show a 0 = K.mul (a 0) K.one by lib_ring) (show a 0 = K.mul K.one (a 0) by lib_ring) (O.le_refl (a 0))
  | k + 1, hk => by
    rcases hdec (a (k + 1)) with h0 | h0
    · -- a_{k+1} = 0 ⇒ a_{k+2} = 0: both sides vanish
      have h2 := hz (k + 1) h0
      show O.le (K.mul (a 0) (K.mul (pw K (a (k + 2)) k) (a (k + 2)))) (K.mul (pw K (a (k + 1)) (k + 1)) (a (k + 1)))
      rw [h2, h0]
      exact congr_le K O (show K.zero = K.mul (a 0) (K.mul (pw K K.zero k) K.zero) by lib_ring)
        (show K.zero = K.mul (pw K K.zero (k + 1)) K.zero by lib_ring) (O.le_refl _)
    · have hk' : k + 1 ≤ N := Nat.le_trans (Nat.le_succ _) hk
      have ih := lc_pow_nn hdec h10 a N hnn hz hlc k hk'
      have hlcp := pw_mono K O _ _ (O.mul_nonneg _ _ (hnn k) (hnn (k + 2))) (hlc k hk) (k + 1)
      rw [LibEsymRev.pw_mul2, LibEsymRev.pw_mul2] at hlcp
      have h1 := O.mul_le_mul_right _ _ (pw K (a (k + 2)) (k + 1)) ih (pw_nonneg K O _ (hnn (k + 2)) _)
      have h2 := O.le_trans _ _ _ h1 hlcp
      apply O.pos_cancel _ _ (pw K (a (k + 1)) k) (pw_nonneg K O _ (hnn (k + 1)) k) (LibNewtonRev.pw_ne K O _ h10 h0 k)
      change O.le _ (K.mul (K.mul (pw K (a (k + 1)) k) (a (k + 1))) (K.mul (pw K (a (k + 1)) k) (a (k + 1)))) at h2
      change O.le (K.mul (K.mul (a 0) (pw K (a (k + 2)) (k + 1))) (pw K (a (k + 1)) k))
        (K.mul (K.mul (K.mul (pw K (a (k + 1)) k) (a (k + 1))) (a (k + 1))) (pw K (a (k + 1)) k))
      exact congr_le K O (by lib_ring) (by lib_ring) h2

/-- **Maclaurin for nonnegative entries** (zeros allowed, any n). -/
theorem maclaurin_nn (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    ∀ k, k + 1 ≤ l.length → O.le (K.mul (aseq K l 0) (pw K (aseq K l (k + 1)) k)) (pw K (aseq K l k) (k + 1)) := by
  apply lc_pow_nn K O hdec h10 (aseq K l) l.length
  · intro k
    exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (fct_nn K O k) (fct_nn K O _)) (esym_nn K O l hx k)
  · intro k hk
    unfold aseq at hk ⊢
    rcases hdec (esym K l k) with he | he
    · rw [esym_zero_next K O h10 l hx k he]; lib_ring
    · -- the factorial factors are nonzero, so e_k = 0 — contradiction
      exfalso
      have hf1 := (fct_pos K O h10 k).2
      have hf2 := (fct_pos K O h10 (l.length - k)).2
      exact mul_ne K O _ _ (mul_ne K O _ _ hf1 hf2) he hk
  · intro k hk
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hk
    exact lc_step K O l k c hc (LibNewtonAll.newton_all K O h10 k (c + 1) l (hc.trans (Nat.succ_add (k + 1) c)))

end LibMaclaurinNN
#print axioms LibMaclaurinNN.esym_zero_next
#print axioms LibMaclaurinNN.maclaurin_nn

#print axioms LibMaclaurinNN.lc_pow_nn
