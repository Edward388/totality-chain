/-
  lang/CancelFull — LGL Shimura step, piece E10 (toward assoc_all, step C1 closed: the cancellation law in every
  position). On y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over a field-like ring (FD), assume nonsingularity at the points of
  order 2: if y^2 = g(x) and 2y = 0 then g'(x) ≠ 0 (hns). Then for all points P, Q of the curve
      (P + Q) + (−Q) = P                                                                             (cancel_full)
  Cases: P or Q = O (lang/CancelAll.cancel_O_l, cancel_O_r); x_P = x_Q (lang/CancelSame); x_P ≠ x_Q with x(P + Q) ≠ x_Q
  (lang/CancelAll.cancel_gen); x(P + Q) = x_Q with 2 y_Q ≠ 0 (lang/CancelTan); x(P + Q) = x_Q with 2 y_Q = 0 is
  impossible, since the chord is then tangent at Q (lang/ChordTan.chord_tangent: m · 2 y_Q = g'(x_Q)), forcing
  g'(x_Q) = 0 against hns.
    cancel_full
  Lean 4 core plus lang/CancelAll, lang/CancelTan, lang/CancelSame; proofs by hand (lib_ring), no axioms.
-/
import lang.CancelAll
import lang.CancelTan
import lang.CancelSame

namespace CancelFull

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup AssocGP

section
variable {R : Type} (K : CRing R)

/-- **(P + Q) + (−Q) = P for all points of a curve nonsingular at its points of order 2.** -/
theorem cancel_full (F : FD K) (a2 a4 a6 : R)
    (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) :
    ∀ P Q : Pt R, OnC K a2 a4 a6 P → OnC K a2 a4 a6 Q →
      padd K F a2 a4 (padd K F a2 a4 P Q) (pneg K Q) = P
  | Pt.O, Q, _, _ => CancelAll.cancel_O_l K F a2 a4 Q
  | Pt.A x1 y1, Pt.O, _, _ => CancelAll.cancel_O_r K F a2 a4 (Pt.A x1 y1)
  | Pt.A x1 y1, Pt.A x2 y2, h1, h2 => by
    have h1' : K.mul y1 y1 = gc K a2 a4 a6 x1 := h1
    have h2' : K.mul y2 y2 = gc K a2 a4 a6 x2 := h2
    cases h12 : F.isz (K.add x1 (K.neg x2)) with
    | true =>
      have e : x1 = x2 := eq_of_isz K F _ _ h12
      subst e
      exact CancelSame.cancel_same K F a2 a4 a6 x1 y1 y2 h1' h2'
    | false =>
      cases hS : F.isz (K.add (x3 K (pp K a2 (slope K y1 y2 (F.inv (K.add x1 (K.neg x2))))) x1 x2) (K.neg x2)) with
      | false => exact CancelAll.cancel_gen K F a2 a4 x1 y1 x2 y2 h12 hS
      | true =>
        cases hy : F.isz (K.add y2 y2) with
        | false => exact CancelTan.cancel_tan K F a2 a4 a6 x1 y1 x2 y2 h1' h2' h12 hS hy
        | true =>
          have hd := F.hi _ h12
          have hx : x3 K (pp K a2 (slope K y1 y2 (F.inv (K.add x1 (K.neg x2))))) x1 x2 = x2 := eq_of_isz K F _ _ hS
          have ct := ChordTan.chord_tangent K a2 a4 a6 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2))) h1' h2' hd hx
          have z : dg K a2 a4 x2 = K.zero := by
            rw [← ct, F.hz _ hy]
            lib_ring
          have k := hns x2 y2 h2' hy
          rw [isz_of_zero K F _ z] at k
          exact Bool.noConfusion k

end

end CancelFull

#print axioms CancelFull.cancel_full
