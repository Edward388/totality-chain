/-
  lib/E1NN.lean — T46 shared library: E_{k+1} ≤ E_1^{k+1} for nonnegative entries (zeros allowed).

    e1_nn    x_i ≥ 0, a_k = k!(n−k)! e_k:  a_0^k a_{k+1} ≤ a_1^{k+1}     (k + 1 ≤ n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ESuperNN

namespace LibE1NN
open DetChain LibRing LibNewton YMChain LibPascalLC LibNewtonRev LibMaclaurinN LibLCRatio LibESuperNN LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem e1_nn (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R)
    (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) (hn : k + 1 ≤ l.length) :
    O.le (K.mul (pw K (aseq K l 0) k) (aseq K l (k + 1))) (pw K (aseq K l 1) (k + 1)) := by
  rcases hdec (aseq K l (k + 1)) with hz | hz
  · rw [hz]
    exact congr_le K O (show K.zero = K.mul (pw K (aseq K l 0) k) K.zero by lib_ring) rfl
      (pw_nonneg K O _ (aseq_nn K O l hx 1) _)
  · apply lc_e1 K O (aseq K l) (k + 1) _ _ k (Nat.le_refl _)
    · intro j hj
      obtain ⟨c, hc⟩ := LibNatSub.le_ex hj
      exact ⟨aseq_nn K O l hx j, nz_down K O hdec h10 l hx c j (hc ▸ hz)⟩
    · intro j hj
      obtain ⟨c, hc⟩ := LibNatSub.le_ex (Nat.le_trans hj hn)
      exact lc_step K O l j c hc (LibNewtonAll.newton_all K O h10 j (c + 1) l (hc.trans (Nat.succ_add (j + 1) c)))

end LibE1NN

#print axioms LibE1NN.e1_nn
