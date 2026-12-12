/-
  lib/LCSuper.lean — T46 shared library: superadditivity of log-concave sequences, E_a E_b ≥ E_{a+b}.

    lc_tp2      positive log-concave (indices ≤ N):  a_s a_{s+k+1} ≤ a_{s+1} a_{s+k}
    lc_super    positive log-concave:  a_0 a_{i+(i+d)} ≤ a_i a_{i+d}     (2i + d ≤ N)
    e_super     positive entries, a_k = k!(n−k)! e_k:  a_0 a_{i+(i+d)} ≤ a_i a_{i+d}   (E_i E_j ≥ E_{i+j}, E_k = e_k / C(n,k))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MaclaurinAll

namespace LibLCSuper
open DetChain LibRing YMChain LibPascalLC LibNewtonRev LibMaclaurinN

variable {R : Type} (K : CRing R) (O : ORing K)

theorem lc_tp2 (a : Nat → R) (N : Nat) (hpos : ∀ k, k ≤ N → O.le K.zero (a k) ∧ a k ≠ K.zero)
    (hlc : ∀ k, k + 2 ≤ N → O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) (s : Nat) :
    ∀ k, s + k + 1 ≤ N → O.le (K.mul (a s) (a (s + k + 1))) (K.mul (a (s + 1)) (a (s + k)))
  | 0, _ => congr_le K O rfl (by show K.mul (a s) (a (s + 1)) = K.mul (a (s + 1)) (a s); lib_ring) (O.le_refl _)
  | k + 1, hk => by
    have hk' : s + k + 1 ≤ N := Nat.le_trans (Nat.le_succ _) hk
    have ih := lc_tp2 a N hpos hlc s k hk'
    have pk := hpos (s + k) (Nat.le_trans (Nat.le_succ _) hk')
    have pk1 := hpos (s + k + 1) hk'
    have pk2 := hpos (s + k + 2) hk
    have ps := hpos s (Nat.le_trans (Nat.le_add_right s (k + 2)) hk)
    have ps1 := hpos (s + 1) (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right s (k + 1))) hk)
    have h1 := O.mul_le_mul_right _ _ (K.mul (a (s + k)) (a (s + k + 2))) ih (O.mul_nonneg _ _ pk.1 pk2.1)
    have h2 := O.mul_le_mul_right _ _ (K.mul (a (s + 1)) (a (s + k))) (hlc (s + k) hk) (O.mul_nonneg _ _ ps1.1 pk.1)
    have h3 := O.le_trans _ _ _ h1 (congr_le K O (by lib_ring) rfl h2)
    show O.le (K.mul (a s) (a (s + k + 2))) (K.mul (a (s + 1)) (a (s + k + 1)))
    apply O.pos_cancel _ _ (K.mul (a (s + k)) (a (s + k + 1))) (O.mul_nonneg _ _ pk.1 pk1.1) (mul_ne K O _ _ pk.2 pk1.2)
    exact congr_le K O (by lib_ring) (by lib_ring) h3

theorem lc_super (a : Nat → R) (N : Nat) (hpos : ∀ k, k ≤ N → O.le K.zero (a k) ∧ a k ≠ K.zero)
    (hlc : ∀ k, k + 2 ≤ N → O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ i d, i + (i + d) ≤ N → O.le (K.mul (a 0) (a (i + (i + d)))) (K.mul (a i) (a (i + d)))
  | 0, d, _ => by rw [Nat.zero_add, Nat.zero_add]; exact O.le_refl _
  | i + 1, d, h => by
    -- (i+1) + (i+1+d) = i + (i + (d+2))
    have e1 : i + 1 + (i + 1 + d) = i + (i + (d + 2)) := by
      rw [Nat.succ_add i (i + 1 + d), Nat.succ_add i d]; rfl
    have e2 : i + 1 + d = i + (d + 1) := (Nat.succ_add i d).trans rfl
    rw [e1] at h ⊢
    have ih := lc_super a N hpos hlc i (d + 2) h
    have tp := lc_tp2 K O a N hpos hlc i (d + 1) (Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_assoc])) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left i i) (d + 2)) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc (i + i) d 2 ▸ (Nat.add_assoc i i (d + 2)).symm ▸ rfl)) h)))
    rw [e2]
    show O.le _ (K.mul (a (i + 1)) (a (i + (d + 1))))
    exact O.le_trans _ _ _ ih (congr_le K O rfl rfl tp)

/-- **E_i E_j ≥ E_{i+j}** for positive entries (a_k = k!(n−k)! e_k, a_0 = n!), j = i + d. -/
theorem e_super (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) :
    ∀ i d, i + (i + d) ≤ l.length → O.le (K.mul (aseq K l 0) (aseq K l (i + (i + d)))) (K.mul (aseq K l i) (aseq K l (i + d))) := by
  apply lc_super K O (aseq K l) l.length
  · intro k hk
    have f1 := fct_pos K O h10 k
    have f2 := fct_pos K O h10 (l.length - k)
    have f3 := esym_pos K O h10 l hx k hk
    exact ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ f1.1 f2.1) f3.1, mul_ne K O _ _ (mul_ne K O _ _ f1.2 f2.2) f3.2⟩
  · intro k hk
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hk
    exact lc_step K O l k c hc (LibNewtonAll.newton_all K O h10 k (c + 1) l (hc.trans (Nat.succ_add (k + 1) c)))

end LibLCSuper

#print axioms LibLCSuper.lc_tp2
#print axioms LibLCSuper.lc_super
#print axioms LibLCSuper.e_super
