/-
  lib/PolyPert.lean — T46 shared library: propagation of coefficient bounds through polynomial evaluation
  (coefficient-list polynomials of lib/PolyShift, lib/PolyArith).
    BndL, ev_bnd     |c_i| ≤ e_i for all i, x ≥ 0  ⇒  |p(x)| ≤ e(x)
    bndl_nn, ev_bnd_h    then e has nonnegative coefficients, and 0 ≤ x ≤ h  ⇒  |p(x)| ≤ e(h)
    pert             coefficient bounds for p − p′  ⇒  |p(x) − p′(x)| ≤ e(h) on [0, h]
    bchk, bchk_sound     Boolean check over Q of the coefficient bounds
    ex_pert          |x^3 − x/2| ≤ 3/2 on [0, 1] (checked by rfl)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyArith

namespace LibPolyPert
open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyArith

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- coefficientwise bounds (lists of equal length). -/
def BndL : List R → List R → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | e :: es, c :: cs => And (Bnd K O e c) (BndL es cs)

/-- **Evaluation of bounded coefficients.** -/
theorem ev_bnd {x : R} (hx : O.le K.zero x) : ∀ e p, BndL K O e p → Bnd K O (ev K e x) (ev K p x)
  | [], [], _ => bnd_zero K O (O.le_refl _)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: es, _ :: cs, ⟨h1, h2⟩ => bnd_add K O h1 (bnd_scale K O hx (ev_bnd hx es cs h2))

theorem bndl_nn : ∀ e p, BndL K O e p → AllNN K O e
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: es, _ :: cs, ⟨h1, h2⟩ => ⟨bnd_nonneg K O h1, bndl_nn es cs h2⟩

/-- **Bound on an interval [0, h].** -/
theorem ev_bnd_h (e p : List R) (h : BndL K O e p) {x hh : R} (hx : O.le K.zero x) (hxh : O.le x hh) :
    Bnd K O (ev K e hh) (ev K p x) :=
  bnd_mono K O (ev_mono K O hx hxh e (bndl_nn K O e p h)) (ev_bnd K O hx e p h)

/-- **Perturbation.** -/
theorem pert (e p p' : List R) (h : BndL K O e (subL K p p')) {x hh : R} (hx : O.le K.zero x) (hxh : O.le x hh) :
    Bnd K O (ev K e hh) (K.add (ev K p x) (K.neg (ev K p' x))) := by
  have := ev_bnd_h K O e _ h hx hxh
  rw [ev_subL] at this; exact this
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

/-- checks 0 ≤ e − c and 0 ≤ e + c coefficientwise. -/
def bchk : List Q → List Q → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | e :: es, c :: cs => nnQ (ratR.add e (ratR.neg c)) && nnQ (ratR.add e c) && bchk es cs

theorem bchk_sound : ∀ e p, bchk e p = true → BndL ratR ratO e p
  | [], [], _ => trivial
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | e :: es, c :: cs, h =>
    ⟨⟨le_congr ratR ratO (by lib_ring) (by lib_ring)
        (ratO.add_le_add _ _ _ _ (ratO.le_refl (ratR.neg e)) (nnQ_sound _ (andr _ _ (andl _ _ h)))),
      le_of_sub_nn ratR ratO (nnQ_sound _ (andl _ _ (andl _ _ h)))⟩, bchk_sound es cs (andr _ _ h)⟩

/-- **Example: |x^3 − x/2| ≤ 3/2 on [0, 1].** -/
theorem ex_pert : ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one →
    Bnd ratR ratO (mkQ 3 1) (ev ratR [ratR.zero, mkQ (-1) 1, ratR.zero, ratR.one] x) := fun x h0 h1 => by
  have h := ev_bnd_h ratR ratO [ratR.zero, mkQ 1 1, ratR.zero, ratR.one] [ratR.zero, mkQ (-1) 1, ratR.zero, ratR.one]
    (bchk_sound _ _ rfl) h0 h1
  have e : ev ratR [ratR.zero, mkQ 1 1, ratR.zero, ratR.one] ratR.one = mkQ 3 1 := rfl
  rw [e] at h; exact h

end LibPolyPert

#print axioms LibPolyPert.ev_bnd
#print axioms LibPolyPert.bndl_nn
#print axioms LibPolyPert.ev_bnd_h
#print axioms LibPolyPert.pert
#print axioms LibPolyPert.bchk_sound
#print axioms LibPolyPert.ex_pert
