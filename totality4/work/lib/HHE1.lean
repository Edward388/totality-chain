/-
  lib/HHE1.lean — T46 shared library: h_1 h_k ≤ (k+1) h_(k+1) and e_1^k ≤ k! h_k for nonnegative entries.

    hstep_e1   a ≥ 0, g ≥ 0, g 0 = 1, g_1 g_k ≤ (k+1) g_(k+1) for all k:
               g_1 · hstep a g k ≤ (k+1) g_(k+1) + k a · hstep a g k
    hh_e1      x_i ≥ 0:  h_1 · h_k ≤ (k+1) · h_(k+1)      (reverse of EsymE1.e1_ek_all)
    hh_fact    x_i ≥ 0:  e_1^k ≤ k! · h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymE1
import lib.HHPow

namespace LibHHE1
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hstep_e1 (a : R) (ha : O.le K.zero a) (g : Nat → R) (hg : ∀ k, O.le K.zero (g k)) (hg0 : g 0 = K.one)
    (hG : ∀ k, O.le (K.mul (g 1) (g k)) (K.mul (castN K (k + 1)) (g (k + 1)))) :
    ∀ k, O.le (K.mul (g 1) (hstep K a g k))
      (K.add (K.mul (castN K (k + 1)) (g (k + 1))) (K.mul (K.mul (castN K k) a) (hstep K a g k)))
  | 0 => by
    show O.le (K.mul (g 1) (g 0)) (K.add (K.mul (K.add K.one K.zero) (g 1)) (K.mul (K.mul K.zero a) (g 0)))
    rw [hg0]
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl (g 1))
  | k + 1 => by
    have ih := hstep_e1 a ha g hg hg0 hG k
    have hH := hstep_nn K O a ha g hg k
    have h1 := hG (k + 1)
    have h2 := O.mul_le_mul_right _ _ _ ih ha
    have h3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ha ha) hH
    show O.le (K.mul (g 1) (K.add (g (k + 1)) (K.mul a (hstep K a g k))))
      (K.add (K.mul (K.add K.one (castN K (k + 1))) (g (k + 1 + 1)))
        (K.mul (K.mul (K.add K.one (castN K k)) a) (K.add (g (k + 1)) (K.mul a (hstep K a g k)))))
    have h4 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2) h3
    have hc1 : castN K (k + 1 + 1) = K.add K.one (castN K (k + 1)) := rfl
    have hc2 : castN K (k + 1) = K.add K.one (castN K k) := rfl
    rw [hc1, hc2] at h4
    rw [hc2]
    exact congr_le K O (by lib_ring) (by lib_ring) h4

theorem hh_e1 : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    ∀ k, O.le (K.mul (hh K l 1) (hh K l k)) (K.mul (castN K (k + 1)) (hh K l (k + 1)))
  | [], _, k => by
    show O.le (K.mul K.zero (hh K [] k)) (K.mul (castN K (k + 1)) K.zero)
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl K.zero)
  | a :: l, hx, k => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have h := hstep_e1 K O a ha (hh K l) (hh_nn K O l hl) (hh_zero K l) (hh_e1 l hl) k
    show O.le (K.mul (K.add (hh K l 1) (K.mul a (hh K l 0))) (hstep K a (hh K l) k))
      (K.mul (castN K (k + 1)) (K.add (hh K l (k + 1)) (K.mul a (hstep K a (hh K l) k))))
    rw [hh_zero K l]
    have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.mul a (hstep K a (hh K l) k)))
    have hc2 : castN K (k + 1) = K.add K.one (castN K k) := rfl
    rw [hc2] at h2
    show O.le (K.mul (K.add (hh K l 1) (K.mul a K.one)) (hstep K a (hh K l) k))
      (K.mul (K.add K.one (castN K k)) (K.add (hh K l (k + 1)) (K.mul a (hstep K a (hh K l) k))))
    exact congr_le K O (by lib_ring) (by lib_ring) h2

theorem hh_fact (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    ∀ k, O.le (pw K (esym K l 1) k) (K.mul (LibMaclaurinN.fct K k) (hh K l k))
  | 0 => by
    show O.le K.one (K.mul K.one (hh K l 0))
    rw [hh_zero K l]; exact congr_le K O rfl (by lib_ring) (O.le_refl K.one)
  | k + 1 => by
    have ih := hh_fact l hx k
    have he := esym_nn' l hx
    have h1 := O.mul_le_mul_right _ _ _ ih he
    have h2 := O.mul_le_mul_right _ _ _ (hh_e1 K O l hx k) (LibEsymE1.fct_nn K O k)
    rw [LibHHPow.hh_one K l] at h2
    show O.le (K.mul (pw K (esym K l 1) k) (esym K l 1))
      (K.mul (K.mul (LibMaclaurinN.fct K k) (castN K (k + 1))) (hh K l (k + 1)))
    exact O.le_trans _ _ _ h1 (congr_le K O (by lib_ring) (by lib_ring) h2)
where
  esym_nn' (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) : O.le K.zero (esym K l 1) :=
    LibEsymTP2.esym_nn K O l hx 1

end LibHHE1

#print axioms LibHHE1.hstep_e1
#print axioms LibHHE1.hh_e1
#print axioms LibHHE1.hh_fact
