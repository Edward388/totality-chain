/-
  lib/EsymStep.lean — T46 shared library: one step in the index of e_k, bounded by the largest entry.

    Rw_le_R1    0 ≤ x_i ≤ M, Φ ≥ 0 on nonnegative lists:  Σ_i x_i Φ(l∖x_i) ≤ M · Σ_i Φ(l∖x_i)
    esym_step   0 ≤ x_i ≤ M, |l| = k + m:  (k+1) e_(k+1) ≤ m · M · e_k
    esym_step_ge  0 ≤ m ≤ x_i, |l| = k + r:  r · m · e_k ≤ (k+1) e_(k+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerEsym
import lib.EsymTP2

namespace LibEsymStep
open DetChain LibRing LibNewton YMChain LibPascalLC LibDerivEsym LibEulerEsym

variable {R : Type} (K : CRing R) (O : ORing K)

theorem Rw_le_R1 (M : R) : ∀ (l : List R) (Φ : List R → R),
    (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) →
    (∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le K.zero (Φ o)) →
    O.le (Rw K Φ l) (K.mul M (R1 K Φ l))
  | [], _, _, _ => by
    show O.le K.zero (K.mul M K.zero)
    exact congr_le K O rfl (by lib_ring) (O.le_refl K.zero)
  | c :: l, Φ, hx, hΦ => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M := fun x hm => hx x (List.Mem.tail c hm)
    have hl0 : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => (hl x hm).1
    have hΦ' : ∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le K.zero (Φ (c :: o)) := by
      intro o ho
      apply hΦ
      intro x hm
      cases hm with
      | head => exact hc.1
      | tail _ hm' => exact ho x hm'
    have ih := Rw_le_R1 M l (fun o => Φ (c :: o)) hl hΦ'
    have h1 := O.mul_le_mul_right _ _ _ hc.2 (hΦ l hl0)
    show O.le (K.add (K.mul c (Φ l)) (Rw K (fun o => Φ (c :: o)) l))
      (K.mul M (K.add (Φ l) (R1 K (fun o => Φ (c :: o)) l)))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 ih)

theorem esym_step (M : R) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) (k m : Nat)
    (hl : l.length = k + m) :
    O.le (K.mul (castN K (k + 1)) (esym K l (k + 1))) (K.mul (K.mul (castN K m) M) (esym K l k)) := by
  have h := Rw_le_R1 K O M l (fun o => esym K o k) hx (fun o ho => LibEsymTP2.esym_nn K O o ho k)
  rw [euler_esym K l k, deriv_esym K l k m hl] at h
  exact congr_le K O rfl (by lib_ring) h

theorem Rw_ge_R1 (m : R) (hm : O.le K.zero m) : ∀ (l : List R) (Φ : List R → R),
    (∀ x, List.Mem x l → O.le m x) →
    (∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le K.zero (Φ o)) →
    O.le (K.mul m (R1 K Φ l)) (Rw K Φ l)
  | [], _, _, _ => by
    show O.le (K.mul m K.zero) K.zero
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.zero)
  | c :: l, Φ, hx, hΦ => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le m x := fun x hh => hx x (List.Mem.tail c hh)
    have hl0 : ∀ x, List.Mem x l → O.le K.zero x := fun x hh => O.le_trans _ _ _ hm (hl x hh)
    have hΦ' : ∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le K.zero (Φ (c :: o)) := by
      intro o ho
      apply hΦ
      intro x hh
      cases hh with
      | head => exact O.le_trans _ _ _ hm hc
      | tail _ hh' => exact ho x hh'
    have ih := Rw_ge_R1 m hm l (fun o => Φ (c :: o)) hl hΦ'
    have h1 := O.mul_le_mul_right _ _ _ hc (hΦ l hl0)
    show O.le (K.mul m (K.add (Φ l) (R1 K (fun o => Φ (c :: o)) l)))
      (K.add (K.mul c (Φ l)) (Rw K (fun o => Φ (c :: o)) l))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 ih)

theorem esym_step_ge (m : R) (hm : O.le K.zero m) (l : List R) (hx : ∀ x, List.Mem x l → O.le m x) (k r : Nat)
    (hl : l.length = k + r) :
    O.le (K.mul (K.mul (castN K r) m) (esym K l k)) (K.mul (castN K (k + 1)) (esym K l (k + 1))) := by
  have h := Rw_ge_R1 K O m hm l (fun o => esym K o k) hx (fun o ho => LibEsymTP2.esym_nn K O o ho k)
  rw [euler_esym K l k, deriv_esym K l k r hl] at h
  exact congr_le K O (by lib_ring) rfl h

end LibEsymStep

#print axioms LibEsymStep.Rw_le_R1
#print axioms LibEsymStep.esym_step
#print axioms LibEsymStep.esym_step_ge

#print axioms LibEsymStep.Rw_ge_R1
