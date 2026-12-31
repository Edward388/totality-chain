/-
  lib/ESuperNN.lean — T46 shared library: E_i E_j ≥ E_{i+j} for nonnegative entries (zeros allowed).

    nz_down       x_i ≥ 0, a_m ≠ 0 ⇒ a_k ≠ 0 for k ≤ m       (a_k = k!(n−k)! e_k; zeros propagate upward)
    e_super_nn    x_i ≥ 0:  a_0 a_{i+(i+d)} ≤ a_i a_{i+d}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCSuper
import lib.MaclaurinNN

namespace LibESuperNN
open DetChain LibRing LibNewton YMChain LibPascalLC LibNewtonRev LibMaclaurinN LibLCSuper LibEsymTP2 LibEsymE1

variable {R : Type} (K : CRing R) (O : ORing K)

theorem aseq_nn (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) : O.le K.zero (aseq K l k) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ (fct_nn K O k) (fct_nn K O _)) (esym_nn K O l hx k)

theorem nz_step (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) (h : aseq K l (k + 1) ≠ K.zero) : aseq K l k ≠ K.zero := by
  intro hk
  apply h
  unfold aseq at hk ⊢
  rcases hdec (esym K l k) with he | he
  · rw [LibMaclaurinNN.esym_zero_next K O h10 l hx k he]; lib_ring
  · exact absurd hk (mul_ne K O _ _ (mul_ne K O _ _ (fct_pos K O h10 k).2 (fct_pos K O h10 _).2) he)

theorem nz_down (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) : ∀ d m, aseq K l (m + d) ≠ K.zero → aseq K l m ≠ K.zero
  | 0, m, h => h
  | d + 1, m, h => nz_down hdec h10 l hx d m (nz_step K O hdec h10 l hx (m + d) h)

/-- **E_i E_j ≥ E_{i+j}** for nonnegative entries. -/
theorem e_super_nn (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) (i d : Nat) (hn : i + (i + d) ≤ l.length) :
    O.le (K.mul (aseq K l 0) (aseq K l (i + (i + d)))) (K.mul (aseq K l i) (aseq K l (i + d))) := by
  rcases hdec (aseq K l (i + (i + d))) with hz | hz
  · rw [hz]
    exact congr_le K O (show K.zero = K.mul (aseq K l 0) K.zero by lib_ring) rfl
      (O.mul_nonneg _ _ (aseq_nn K O l hx i) (aseq_nn K O l hx (i + d)))
  · apply lc_super K O (aseq K l) (i + (i + d)) _ _ i d (Nat.le_refl _)
    · intro k hk
      obtain ⟨c, hc⟩ := LibNatSub.le_ex hk
      exact ⟨aseq_nn K O l hx k, nz_down K O hdec h10 l hx c k (hc ▸ hz)⟩
    · intro k hk
      obtain ⟨c, hc⟩ := LibNatSub.le_ex (Nat.le_trans hk hn)
      exact lc_step K O l k c hc (LibNewtonAll.newton_all K O h10 k (c + 1) l (hc.trans (Nat.succ_add (k + 1) c)))

end LibESuperNN

#print axioms LibESuperNN.e_super_nn

#print axioms LibESuperNN.aseq_nn
#print axioms LibESuperNN.nz_step
#print axioms LibESuperNN.nz_down
