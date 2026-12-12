/-
  lib/EsymSublist.lean — T46 shared library: e_k and h_k are monotone under sublists (nonnegative entries).

    esym_sub     S ⊑ l, entries of l ≥ 0 ⇒ e_k(S) ≤ e_k(l)
    hstep_mono   c ≥ 0, g ≤ g' pointwise ⇒ hstep c g ≤ hstep c g'
    hh_sub       S ⊑ l, entries of l ≥ 0 ⇒ h_k(S) ≤ h_k(l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymExt
import lib.Esym2Var

namespace LibEsymSublist
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2

variable {R : Type} (K : CRing R) (O : ORing K)

theorem esym_sub {S l : List R} (h : List.Sublist S l) :
    (∀ x, List.Mem x l → O.le K.zero x) → ∀ k, O.le (esym K S k) (esym K l k) := by
  induction h with
  | slnil => intro _ k; exact O.le_refl _
  | cons a h' ih =>
    intro hl k
    have hl' : ∀ x, List.Mem x _ → O.le K.zero x := fun x hm => hl x (List.Mem.tail a hm)
    exact O.le_trans _ _ _ (ih hl' k) (LibEsymExt.esym_cons_ge K O a (hl a (List.Mem.head _)) _ hl' k)
  | cons_cons a h' ih =>
    intro hl k
    have hl' : ∀ x, List.Mem x _ → O.le K.zero x := fun x hm => hl x (List.Mem.tail a hm)
    have ha := hl a (List.Mem.head _)
    cases k with
    | zero => rw [LibEsym2Var.esym_zero_ K, LibEsym2Var.esym_zero_ K]; exact O.le_refl _
    | succ k =>
      show O.le (K.add (esym K _ (k + 1)) (K.mul a (esym K _ k))) (K.add (esym K _ (k + 1)) (K.mul a (esym K _ k)))
      exact O.add_le_add _ _ _ _ (ih hl' (k + 1))
        (congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ (ih hl' k) ha))

theorem hstep_mono (c : R) (hc : O.le K.zero c) (g g' : Nat → R) (hg : ∀ k, O.le (g k) (g' k)) :
    ∀ k, O.le (hstep K c g k) (hstep K c g' k)
  | 0 => hg 0
  | k + 1 => by
    show O.le (K.add (g (k + 1)) (K.mul c (hstep K c g k))) (K.add (g' (k + 1)) (K.mul c (hstep K c g' k)))
    exact O.add_le_add _ _ _ _ (hg (k + 1))
      (congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ (hstep_mono c hc g g' hg k) hc))

theorem hh_sub {S l : List R} (h : List.Sublist S l) :
    (∀ x, List.Mem x l → O.le K.zero x) → ∀ k, O.le (hh K S k) (hh K l k) := by
  induction h with
  | slnil => intro _ k; exact O.le_refl _
  | cons a h' ih =>
    intro hl k
    have hl' : ∀ x, List.Mem x _ → O.le K.zero x := fun x hm => hl x (List.Mem.tail a hm)
    exact O.le_trans _ _ _ (ih hl' k) (hh_mono K O a (hl a (List.Mem.head _)) _ hl' k)
  | cons_cons a h' ih =>
    intro hl k
    have hl' : ∀ x, List.Mem x _ → O.le K.zero x := fun x hm => hl x (List.Mem.tail a hm)
    exact hstep_mono K O a (hl a (List.Mem.head _)) _ _ (ih hl') k

end LibEsymSublist

#print axioms LibEsymSublist.esym_sub
#print axioms LibEsymSublist.hstep_mono
#print axioms LibEsymSublist.hh_sub
