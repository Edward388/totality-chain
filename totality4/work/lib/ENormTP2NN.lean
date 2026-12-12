/-
  lib/ENormTP2NN.lean — T46 shared library: TP2 of the normalized elementary symmetric sequence, zeros allowed.

    e_norm_tp2_nn   x_i ≥ 0, a_k = k!(n−k)! e_k:  a_s a_{s+k+1} ≤ a_{s+1} a_{s+k}      (s + k + 1 ≤ n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ESuperNN

namespace LibENormTP2NN
open DetChain LibRing LibNewton YMChain LibPascalLC LibNewtonRev LibMaclaurinN LibLCSuper LibESuperNN

variable {R : Type} (K : CRing R) (O : ORing K)

theorem e_norm_tp2_nn (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) (s k : Nat) (hn : s + k + 1 ≤ l.length) :
    O.le (K.mul (aseq K l s) (aseq K l (s + k + 1))) (K.mul (aseq K l (s + 1)) (aseq K l (s + k))) := by
  rcases hdec (aseq K l (s + k + 1)) with hz | hz
  · rw [hz]
    exact congr_le K O (show K.zero = K.mul (aseq K l s) K.zero by lib_ring) rfl
      (O.mul_nonneg _ _ (aseq_nn K O l hx _) (aseq_nn K O l hx _))
  · apply lc_tp2 K O (aseq K l) (s + k + 1) _ _ s k (Nat.le_refl _)
    · intro j hj
      obtain ⟨c, hc⟩ := LibNatSub.le_ex hj
      exact ⟨aseq_nn K O l hx j, nz_down K O hdec h10 l hx c j (hc ▸ hz)⟩
    · intro j hj
      obtain ⟨c, hc⟩ := LibNatSub.le_ex (Nat.le_trans hj hn)
      exact lc_step K O l j c hc (LibNewtonAll.newton_all K O h10 j (c + 1) l (hc.trans (Nat.succ_add (j + 1) c)))

end LibENormTP2NN

#print axioms LibENormTP2NN.e_norm_tp2_nn
