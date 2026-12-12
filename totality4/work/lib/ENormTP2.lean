/-
  lib/ENormTP2.lean — T46 shared library: the normalized elementary symmetric sequence is TP2 (positive entries).

    e_norm_tp2   a_k = k!(n−k)! e_k:  a_s a_{s+k+1} ≤ a_{s+1} a_{s+k}     (E_s E_{s+k+1} ≤ E_{s+1} E_{s+k})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCSuper

namespace LibENormTP2
open DetChain LibRing YMChain LibNewtonRev LibMaclaurinN LibLCSuper

variable {R : Type} (K : CRing R) (O : ORing K)

theorem e_norm_tp2 (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) (s k : Nat)
    (hk : s + k + 1 ≤ l.length) :
    O.le (K.mul (aseq K l s) (aseq K l (s + k + 1))) (K.mul (aseq K l (s + 1)) (aseq K l (s + k))) := by
  apply lc_tp2 K O (aseq K l) l.length _ _ s k hk
  · intro j hj
    have f1 := fct_pos K O h10 j
    have f2 := fct_pos K O h10 (l.length - j)
    have f3 := esym_pos K O h10 l hx j hj
    exact ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ f1.1 f2.1) f3.1, mul_ne K O _ _ (mul_ne K O _ _ f1.2 f2.2) f3.2⟩
  · intro j hj
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hj
    exact lc_step K O l j c hc (LibNewtonAll.newton_all K O h10 j (c + 1) l (hc.trans (Nat.succ_add (j + 1) c)))

end LibENormTP2

#print axioms LibENormTP2.e_norm_tp2
