/-
  lang/CancelAll — LGL Shimura step, piece E10 (toward assoc_all, step C1: the cancellation law (P + Q) + (−Q) = P for
  the group law padd of lang/ChordGroup). This piece: the cases with O (cancel_O_l, cancel_O_r) and the general chord
  case x_P ≠ x_Q, x(P + Q) ≠ x_Q (cancel_gen, from lang/ChordCancel). The remaining cases (x(P + Q) = x_Q, so
  P + Q = −Q by lang/ChordTan, and x_P = x_Q) are the next pieces.
    cancel_O_l, cancel_O_r, cancel_gen
  Lean 4 core plus lang/AssocGP, lang/ChordCancel; proofs by hand, no axioms.
-/
import lang.AssocGP
import lang.ChordCancel

namespace CancelAll

open DetChain LibRing ChordThird ChordPoint ChordRat ChordGroup AssocGP

section
variable {R : Type} (K : CRing R)

/-- (O + Q) + (−Q) = O. -/
theorem cancel_O_l (F : FD K) (a2 a4 : R) (Q : Pt R) :
    padd K F a2 a4 (padd K F a2 a4 Pt.O Q) (pneg K Q) = Pt.O :=
  add_neg K F a2 a4 Q

/-- (P + O) + (−O) = P. -/
theorem cancel_O_r (F : FD K) (a2 a4 : R) (P : Pt R) :
    padd K F a2 a4 (padd K F a2 a4 P Pt.O) (pneg K Pt.O) = P := by
  show padd K F a2 a4 (padd K F a2 a4 P Pt.O) Pt.O = P
  rw [add_O_r K F a2 a4 (padd K F a2 a4 P Pt.O), add_O_r K F a2 a4 P]

/-- **(P + Q) + (−Q) = P** when x_P ≠ x_Q and x(P + Q) ≠ x_Q. -/
theorem cancel_gen (F : FD K) (a2 a4 x1 y1 x2 y2 : R) (h12 : F.isz (K.add x1 (K.neg x2)) = false)
    (hS : F.isz (K.add (x3 K (pp K a2 (slope K y1 y2 (F.inv (K.add x1 (K.neg x2))))) x1 x2) (K.neg x2)) = false) :
    padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x2 y2)) (pneg K (Pt.A x2 y2)) = Pt.A x1 y1 := by
  rw [sum_chord K F a2 a4 x1 y1 x2 y2 h12]
  show padd K F a2 a4 (Pt.A (x3 K (pp K a2 (slope K y1 y2 (F.inv (K.add x1 (K.neg x2))))) x1 x2) (ySum K a2 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2))))) (Pt.A x2 (K.neg y2)) = Pt.A x1 y1
  rw [sum_chord K F a2 a4 _ _ x2 (K.neg y2) hS]
  unfold chordP
  rw [ChordCancel.cancel_x K a2 x1 y1 x2 y2 _ _ (F.hi _ h12) (F.hi _ hS),
    ChordCancel.cancel_y K a2 x1 y1 x2 y2 _ _ (F.hi _ h12) (F.hi _ hS)]

end

end CancelAll

#print axioms CancelAll.cancel_O_l
#print axioms CancelAll.cancel_O_r
#print axioms CancelAll.cancel_gen
