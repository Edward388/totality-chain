/-
  lib/PsumRemoveIneq.lean — T46 shared library: p_1 p_k against p_(k+1) for entries in a range.

    psum_remove_le   0 ≤ x_i ≤ M, n = m + 1:   p_1 p_k ≤ p_(k+1) + m · M · p_k
    psum_remove_ge   0 ≤ c ≤ x_i, n = m + 1:   p_(k+1) + m · c · p_k ≤ p_1 p_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumRemove
import lib.EsymStep
import lib.PsumBasic

namespace LibPsumRemoveIneq
open DetChain LibRing LibNewton YMChain LibPascalLC LibDerivEsym LibEulerEsym LibPsumRemove

variable {R : Type} (K : CRing R) (O : ORing K)

theorem R1_psum' (k m : Nat) (l : List R) (hl : l.length = m + 1) :
    R1 K (fun o => psum K o k) l = K.mul (castN K m) (psum K l k) := by
  have h := R1_psum K k l
  rw [hl] at h
  have e : castN K (m + 1) = K.add K.one (castN K m) := rfl
  rw [e] at h
  have : R1 K (fun o => psum K o k) l =
      K.add (K.add (R1 K (fun o => psum K o k) l) (psum K l k)) (K.neg (psum K l k)) := by lib_ring
  rw [this, h]; lib_ring

theorem Rw_psum' (k : Nat) (l : List R) :
    Rw K (fun o => psum K o k) l = K.add (K.mul (psum K l 1) (psum K l k)) (K.neg (psum K l (k + 1))) := by
  have h := Rw_psum K k l
  have : Rw K (fun o => psum K o k) l =
      K.add (K.add (Rw K (fun o => psum K o k) l) (psum K l (k + 1))) (K.neg (psum K l (k + 1))) := by lib_ring
  rw [this, h]

theorem psum_remove_le (M : R) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) (k m : Nat)
    (hl : l.length = m + 1) :
    O.le (K.mul (psum K l 1) (psum K l k)) (K.add (psum K l (k + 1)) (K.mul (K.mul (castN K m) M) (psum K l k))) := by
  have h := LibEsymStep.Rw_le_R1 K O M l (fun o => psum K o k) hx (fun o ho => LibPsumBasic.psum_nn K O k o ho)
  rw [Rw_psum' K k l, R1_psum' K k m l hl] at h
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (psum K l (k + 1))))

theorem psum_remove_ge (c : R) (hc : O.le K.zero c) (l : List R) (hx : ∀ x, List.Mem x l → O.le c x) (k m : Nat)
    (hl : l.length = m + 1) :
    O.le (K.add (psum K l (k + 1)) (K.mul (K.mul (castN K m) c) (psum K l k))) (K.mul (psum K l 1) (psum K l k)) := by
  have h := LibEsymStep.Rw_ge_R1 K O c hc l (fun o => psum K o k) hx (fun o ho => LibPsumBasic.psum_nn K O k o ho)
  rw [Rw_psum' K k l, R1_psum' K k m l hl] at h
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (psum K l (k + 1))))

end LibPsumRemoveIneq

#print axioms LibPsumRemoveIneq.R1_psum'
#print axioms LibPsumRemoveIneq.psum_remove_le
#print axioms LibPsumRemoveIneq.psum_remove_ge

#print axioms LibPsumRemoveIneq.Rw_psum'
