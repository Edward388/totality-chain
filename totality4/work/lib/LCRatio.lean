/-
  lib/LCRatio.lean — T46 shared library: ratio bounds for positive log-concave sequences, and E_k ≤ E_1^k.

    lc_ratio     a_k > 0, a_k a_{k+2} ≤ a_{k+1}²  ⇒  a_0 a_{k+1} ≤ a_1 a_k
    lc_e1        same hypotheses  ⇒  a_0^k a_{k+1} ≤ a_1^{k+1}
    maclaurin_e1 positive list of length n ≤ 11, a_k = k!(n−k)! e_k:  a_0^k a_{k+1} ≤ a_1^{k+1}   (E_{k+1} ≤ E_1^{k+1})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MaclaurinN

namespace LibLCRatio
open DetChain LibRing YMChain LibPascalLC LibNewtonRev LibChebPow LibMaclaurinN

variable {R : Type} (K : CRing R) (O : ORing K)

theorem lc_ratio (a : Nat → R) (N : Nat) (hpos : ∀ k, k ≤ N → O.le K.zero (a k) ∧ a k ≠ K.zero)
    (hlc : ∀ k, k + 2 ≤ N → O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, k + 1 ≤ N → O.le (K.mul (a 0) (a (k + 1))) (K.mul (a 1) (a k))
  | 0, _ => by show O.le (K.mul (a 0) (a 1)) (K.mul (a 1) (a 0)); exact congr_le K O rfl (by lib_ring) (O.le_refl _)
  | k + 1, hk => by
    show O.le (K.mul (a 0) (a (k + 2))) (K.mul (a 1) (a (k + 1)))
    have hk' : k + 1 ≤ N := Nat.le_trans (Nat.le_succ _) hk
    have ih := lc_ratio a N hpos hlc k hk'
    have pk := hpos k (Nat.le_trans (Nat.le_succ k) hk')
    have pk1 := hpos (k + 1) hk'
    have pk2 := hpos (k + 2) hk
    -- a_0 a_{k+1} · a_k a_{k+2} ≤ a_1 a_k · a_{k+1}²
    have h1 := O.mul_le_mul_right _ _ (K.mul (a k) (a (k + 2))) ih (O.mul_nonneg _ _ pk.1 pk2.1)
    have h2 := O.mul_le_mul_right _ _ (K.mul (a 1) (a k)) (hlc k hk) (O.mul_nonneg _ _ (hpos 1 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) hk')).1 pk.1)
    have h3 := O.le_trans _ _ _ h1 (congr_le K O (by lib_ring) rfl h2)
    let c := K.mul (a k) (a (k + 1))
    have hc0 : O.le K.zero c := O.mul_nonneg _ _ pk.1 pk1.1
    have hc : c ≠ K.zero := mul_ne K O _ _ pk.2 pk1.2
    apply O.pos_cancel _ _ c hc0 hc
    exact congr_le K O (by lib_ring) (by lib_ring) h3

theorem lc_e1 (a : Nat → R) (N : Nat) (hpos : ∀ k, k ≤ N → O.le K.zero (a k) ∧ a k ≠ K.zero)
    (hlc : ∀ k, k + 2 ≤ N → O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ k, k + 1 ≤ N → O.le (K.mul (pw K (a 0) k) (a (k + 1))) (pw K (a 1) (k + 1))
  | 0, _ => by show O.le (K.mul K.one (a 1)) (K.mul K.one (a 1)); exact O.le_refl _
  | k + 1, hk => by
    show O.le (K.mul (pw K (a 0) (k + 1)) (a (k + 2))) (pw K (a 1) (k + 2))
    have hk' : k + 1 ≤ N := Nat.le_trans (Nat.le_succ _) hk
    have ih := lc_e1 a N hpos hlc k hk'
    have hr := lc_ratio K O a N hpos hlc (k + 1) hk
    have p0 := (hpos 0 (Nat.zero_le _)).1
    have p1 := (hpos 1 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) hk')).1
    -- a_0^{k+1} a_{k+2} = a_0^k (a_0 a_{k+2}) ≤ a_0^k a_1 a_{k+1} ≤ a_1 · a_1^{k+1}
    have h1 := O.mul_le_mul_right _ _ (pw K (a 0) k) hr (pw_nonneg K O _ p0 k)
    have h2 := O.mul_le_mul_right _ _ (a 1) ih p1
    have h3 := O.le_trans _ _ _ (congr_le K O rfl (by lib_ring) h1) h2
    exact congr_le K O (show K.mul (K.mul (a 0) (a (k + 2))) (pw K (a 0) k) = K.mul (K.mul (pw K (a 0) k) (a 0)) (a (k + 2)) by lib_ring)
      (show K.mul (pw K (a 1) (k + 1)) (a 1) = pw K (a 1) (k + 2) from rfl) h3

/-- **E_{k+1} ≤ E_1^{k+1} for n ≤ 11** (positive entries; a_k = k!(n−k)! e_k, a_0 = n!). -/
theorem maclaurin_e1 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R) (hn : l.length ≤ 11)
    (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) :
    ∀ k, k + 1 ≤ l.length → O.le (K.mul (pw K (aseq K l 0) k) (aseq K l (k + 1))) (pw K (aseq K l 1) (k + 1)) := by
  apply lc_e1 K O (aseq K l) l.length
  · intro k hk
    have f1 := fct_pos K O h10 k
    have f2 := fct_pos K O h10 (l.length - k)
    have f3 := esym_pos K O h10 l hx k hk
    exact ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ f1.1 f2.1) f3.1, mul_ne K O _ _ (mul_ne K O _ _ f1.2 f2.2) f3.2⟩
  · intro k hk
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hk
    exact lc_step K O l k c hc (LibNewtonSmall.newton_le11 K O hdec h10 k (c + 1)
      (Nat.le_trans (Nat.le_of_eq (hc.trans (Nat.succ_add (k + 1) c)).symm) hn) l (hc.trans (Nat.succ_add (k + 1) c)))

end LibLCRatio

#print axioms LibLCRatio.lc_ratio
#print axioms LibLCRatio.lc_e1
#print axioms LibLCRatio.maclaurin_e1
