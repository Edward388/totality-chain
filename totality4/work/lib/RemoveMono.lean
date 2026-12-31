/-
  lib/RemoveMono.lean — T46 shared library: monotonicity of removal sums (ordered ring).

    R1_mono   Φ ≤ Ψ on nonnegative lists, x_i ≥ 0:  Σ_i Φ(l∖x_i) ≤ Σ_i Ψ(l∖x_i)
    Rw_mono   the same for Σ_i x_i Φ(l∖x_i)
    R1_nn / Rw_nn   Φ ≥ 0 on nonnegative lists, x_i ≥ 0 ⇒ the removal sums are ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerEsym
import lib.PascalLC

namespace LibRemoveMono
open DetChain LibRing YMChain LibPascalLC LibDerivEsym LibEulerEsym

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cons_nn {c : R} (hc : O.le K.zero c) {o : List R} (ho : ∀ x, List.Mem x o → O.le K.zero x) :
    ∀ x, List.Mem x (c :: o) → O.le K.zero x := by
  intro x hm
  cases hm with
  | head => exact hc
  | tail _ hm' => exact ho x hm'

theorem R1_mono : ∀ (l : List R) (Φ Ψ : List R → R), (∀ x, List.Mem x l → O.le K.zero x) →
    (∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le (Φ o) (Ψ o)) → O.le (R1 K Φ l) (R1 K Ψ l)
  | [], _, _, _, _ => O.le_refl _
  | c :: l, Φ, Ψ, hx, h => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    exact O.add_le_add _ _ _ _ (h l hl)
      (R1_mono l (fun o => Φ (c :: o)) (fun o => Ψ (c :: o)) hl (fun o ho => h (c :: o) (cons_nn K O hc ho)))

theorem Rw_mono : ∀ (l : List R) (Φ Ψ : List R → R), (∀ x, List.Mem x l → O.le K.zero x) →
    (∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le (Φ o) (Ψ o)) → O.le (Rw K Φ l) (Rw K Ψ l)
  | [], _, _, _, _ => O.le_refl _
  | c :: l, Φ, Ψ, hx, h => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    have m := O.mul_le_mul_right _ _ _ (h l hl) hc
    exact O.add_le_add _ _ _ _ (congr_le K O (by lib_ring) (by lib_ring) m)
      (Rw_mono l (fun o => Φ (c :: o)) (fun o => Ψ (c :: o)) hl (fun o ho => h (c :: o) (cons_nn K O hc ho)))

theorem R1_nn (l : List R) (Φ : List R → R) (hx : ∀ x, List.Mem x l → O.le K.zero x)
    (h : ∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le K.zero (Φ o)) : O.le K.zero (R1 K Φ l) := by
  have := R1_mono K O l (fun _ => K.zero) Φ hx h
  have z : ∀ l : List R, R1 K (fun _ => K.zero) l = K.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => show K.add K.zero (R1 K (fun _ => K.zero) l) = K.zero; rw [ih]; lib_ring
  rw [z] at this; exact this

theorem Rw_nn (l : List R) (Φ : List R → R) (hx : ∀ x, List.Mem x l → O.le K.zero x)
    (h : ∀ o : List R, (∀ x, List.Mem x o → O.le K.zero x) → O.le K.zero (Φ o)) : O.le K.zero (Rw K Φ l) := by
  have := Rw_mono K O l (fun _ => K.zero) Φ hx h
  have z : ∀ l : List R, Rw K (fun _ => K.zero) l = K.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => show K.add (K.mul c K.zero) (Rw K (fun _ => K.zero) l) = K.zero; rw [ih]; lib_ring
  rw [z] at this; exact this

end LibRemoveMono

#print axioms LibRemoveMono.R1_mono
#print axioms LibRemoveMono.Rw_mono
#print axioms LibRemoveMono.R1_nn
#print axioms LibRemoveMono.Rw_nn

#print axioms LibRemoveMono.cons_nn
