/-
  lib/HHRemoveLe.lean — T46 shared library: removal sums of e_k and h_k are at most n times the sum (x_i ≥ 0).

    hh_remove_le     Σ_i h_k(l∖x_i) ≤ n · h_k
    esym_remove_le   Σ_i e_k(l∖x_i) ≤ n · e_k
    psum_R1_le       Σ_i p_k(l∖x_i) ≤ n · p_k
    psum_Rw_le       Σ_i x_i p_k(l∖x_i) ≤ p_1 · p_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DerivHH
import lib.HHIneq
import lib.SublistLen
import lib.EsymTP2
import lib.HSumGe
import lib.PsumRemove
import lib.PsumBasic

namespace LibHHRemoveLe
open DetChain LibRing LibNewton YMChain LibPascalLC LibDerivEsym LibHDual LibHHBridge LibEsymRev LibDerivHH

variable {R : Type} (K : CRing R) (O : ORing K)

theorem sh_nn (g : Nat → R) (hg : ∀ k, O.le K.zero (g k)) : ∀ k, O.le K.zero (sh K g k)
  | 0 => O.le_refl _
  | k + 1 => hg k

theorem hh_remove_le (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (R1 K (fun o => hh K o k) l) (K.mul (castN K l.length) (hh K l k)) := by
  rw [deriv_hh K l k]
  have t := O.mul_nonneg _ _ (LibEsymTP2.esym_nn K O l hx 1) (sh_nn K O (hh K l) (LibHHIneq.hh_nn K O l hx) k)
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ (O.le_refl (K.add (K.mul (castN K l.length) (hh K l k)) (K.neg (K.mul (esym K l 1) (sh K (hh K l) k))))) t)

theorem add_comm_ (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (LibHSumGe.zero_add_ a).symm
  | b + 1 => (congrArg Nat.succ (add_comm_ a b)).trans (LibPsumRatio.add_one_comm b a).symm

theorem esym_remove_le (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k m : Nat) (hl : l.length = k + m) :
    O.le (R1 K (fun o => esym K o k) l) (K.mul (castN K l.length) (esym K l k)) := by
  rw [deriv_esym K l k m hl]
  have c := LibSublistLen.castN_le_add K O m k
  rw [add_comm_ m k, ← hl] at c
  exact O.mul_le_mul_right _ _ _ c (LibEsymTP2.esym_nn K O l hx k)

theorem psum_R1_le (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (R1 K (fun o => psum K o k) l) (K.mul (castN K l.length) (psum K l k)) := by
  rw [← LibPsumRemove.R1_psum K k l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (R1 K (fun o => psum K o k) l)) (LibPsumBasic.psum_nn K O k l hx))

theorem psum_Rw_le (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (LibEulerEsym.Rw K (fun o => psum K o k) l) (K.mul (psum K l 1) (psum K l k)) := by
  rw [← LibPsumRemove.Rw_psum K k l]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (LibEulerEsym.Rw K (fun o => psum K o k) l)) (LibPsumBasic.psum_nn K O (k + 1) l hx))

end LibHHRemoveLe

#print axioms LibHHRemoveLe.hh_remove_le
#print axioms LibHHRemoveLe.add_comm_
#print axioms LibHHRemoveLe.esym_remove_le
#print axioms LibHHRemoveLe.psum_R1_le
#print axioms LibHHRemoveLe.psum_Rw_le

#print axioms LibHHRemoveLe.sh_nn
