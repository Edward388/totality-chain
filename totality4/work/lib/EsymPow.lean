/-
  lib/EsymPow.lean — T46 shared library: root cancellation and power bounds for elementary symmetric sums.

    pw_le_cancel   0 ≤ a, 0 ≤ b, a^(n+1) ≤ b^(n+1) ⇒ a ≤ b        (ordered ring, decidable zero test)
    esym_chain     x_i > 0 ⇒ e_{k+1}^k ≤ e_k^{k+1}                 (every n; from EsymTP2 + LCPow)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTP2
import lib.LCPow
import lib.MaclaurinN

namespace LibEsymPow
open DetChain LibRing YMChain LibPascalLC LibNewton LibNewtonRev LibEsymRev LibChebPow LibLCPow LibEsymTP2

variable {R : Type} (K : CRing R) (O : ORing K)

/-- Σ_{i<n} a^i b^(n−1−i), the cofactor of a − b in a^n − b^n. -/
def gs (a b : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (K.mul (gs a b n) b) (pw K a n)

theorem gs_id (a b : R) : ∀ n, sub K (pw K a n) (pw K b n) = K.mul (sub K a b) (gs K a b n)
  | 0 => by show sub K K.one K.one = K.mul _ K.zero; unfold sub; lib_ring
  | n + 1 => by
    have ih := gs_id a b n
    show sub K (K.mul (pw K a n) a) (K.mul (pw K b n) b) = K.mul (sub K a b) (K.add (K.mul (gs K a b n) b) (pw K a n))
    unfold sub at ih ⊢
    lib_lc K [ih] [b]

theorem gs_ge (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : ∀ n, O.le (pw K a n) (gs K a b (n + 1))
  | 0 => congr_le K O rfl (show K.add (K.mul K.zero b) (pw K a 0) = pw K a 0 by lib_ring).symm (O.le_refl _)
  | n + 1 => by
    show O.le _ (K.add (K.mul (gs K a b (n + 1)) b) (pw K a (n + 1)))
    have h1 : O.le K.zero (K.mul (gs K a b (n + 1)) b) :=
      O.mul_nonneg _ _ (O.le_trans _ _ _ (pw_nonneg K O a ha n) (gs_ge a b ha hb n)) hb
    exact congr_le K O (show K.add K.zero (pw K a (n + 1)) = pw K a (n + 1) by lib_ring) rfl
      (O.add_le_add _ _ _ _ h1 (O.le_refl _))

/-- **Root cancellation.** -/
theorem pw_le_cancel (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (a b : R)
    (ha : O.le K.zero a) (hb : O.le K.zero b) (n : Nat) (h : O.le (pw K a (n + 1)) (pw K b (n + 1))) : O.le a b := by
  rcases O.le_total a b with hab | hba
  · exact hab
  · have heq : pw K a (n + 1) = pw K b (n + 1) := O.le_antisymm _ _ h (pw_mono K O a b hb hba (n + 1))
    have hz : K.mul (sub K a b) (gs K a b (n + 1)) = K.zero := by
      rw [← gs_id, heq]; unfold sub; lib_ring
    have hd0 : O.le K.zero (sub K a b) :=
      congr_le K O (show K.add b (K.neg b) = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hba (O.le_refl (K.neg b)))
    rcases hdec (sub K a b) with hd | hd
    · have : a = b := by
        have e : a = K.add (sub K a b) b := by unfold sub; lib_ring
        rw [e, hd]; lib_ring
      rw [this]; exact O.le_refl _
    · have hg : gs K a b (n + 1) = K.zero := O.pos_mul_eq_zero _ _ hd0 hd hz
      have hpa : O.le (pw K a n) K.zero := hg ▸ gs_ge K O a b ha hb n
      have hpa0 : pw K a n = K.zero := O.le_antisymm _ _ hpa (pw_nonneg K O a ha n)
      rcases hdec a with ha0 | ha0
      · rw [ha0]; exact hb
      · exact absurd hpa0 (pw_ne K O a h10 ha0 n)

/-- **e_{k+1}^k ≤ e_k^{k+1}** for positive entries (every n, k + 1 ≤ n). -/
theorem esym_chain (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) :
    ∀ k, k + 1 ≤ l.length → O.le (pw K (esym K l (k + 1)) k) (pw K (esym K l k) (k + 1)) := by
  intro k hk
  have h := lc_pow K O h10 (esym K l) l.length (fun j hj => LibMaclaurinN.esym_pos K O h10 l hx j hj)
    (fun j _ => esym_lc K O l (fun x hm => (hx x hm).1) j) k hk
  rw [esym_zero] at h
  exact congr_le K O (by lib_ring) rfl h

end LibEsymPow

#print axioms LibEsymPow.gs_id
#print axioms LibEsymPow.pw_le_cancel
#print axioms LibEsymPow.esym_chain

#print axioms LibEsymPow.gs_ge
