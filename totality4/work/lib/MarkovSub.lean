/-
  lib/MarkovSub.lean — T46 shared library: Markov's inequality in counting form (ordered ring).

    markov_sub   y_i ≥ 0 on l, S a sublist of l with t ≤ y on S:  |S| · t ≤ Σ_l y
    map_nn       f ≥ 0 everywhere ⇒ every entry of l.map f is ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumBasic

namespace LibMarkovSub
open DetChain LibRing LibNewton YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem markov_sub (t : R) {S l : List R} (h : List.Sublist S l) :
    (∀ y, List.Mem y l → O.le K.zero y) → (∀ y, List.Mem y S → O.le t y) →
      O.le (K.mul (castN K S.length) t) (psum K l 1) := by
  induction h with
  | slnil =>
    intro _ _
    show O.le (K.mul K.zero t) K.zero
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.zero)
  | cons a _ ih =>
    intro hl hS
    have h1 := ih (fun y hm => hl y (List.Mem.tail a hm)) hS
    have ha := hl a (List.Mem.head _)
    show O.le _ (K.add (K.mul K.one a) _)
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 ha)
  | cons_cons a _ ih =>
    intro hl hS
    have h1 := ih (fun y hm => hl y (List.Mem.tail a hm)) (fun y hm => hS y (List.Mem.tail a hm))
    have ha := hS a (List.Mem.head _)
    show O.le (K.mul (K.add K.one (castN K _)) t) (K.add (K.mul K.one a) _)
    exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 ha)

theorem map_nn {A : Type} (f : A → R) (hf : ∀ x, O.le K.zero (f x)) : ∀ l : List A, ∀ y, List.Mem y (l.map f) → O.le K.zero y
  | [], _, h => nomatch h
  | a :: l, y, h => by
    cases h with
    | head => exact hf a
    | tail _ hm => exact map_nn f hf l y hm

end LibMarkovSub

#print axioms LibMarkovSub.markov_sub
#print axioms LibMarkovSub.map_nn
