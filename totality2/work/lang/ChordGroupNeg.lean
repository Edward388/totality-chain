/-
  lang/ChordGroupNeg — LGL Shimura step, piece E10 (the group law of lang/ChordGroup and negation). Over field data,
      isz(−a) = isz(a),  inv(−a) = −inv(a)                                                    (isz_neg, inv_neg)
      −(P + Q) = (−P) + (−Q)  for all points                                                       (pneg_add)
  and associativity when one of the three points is O (assoc_O1, assoc_O2, assoc_O3).
    isz_neg, inv_neg, pneg_add, assoc_O1, assoc_O2, assoc_O3
  Lean 4 core plus lang/ChordGroup and lang/TangentNeg; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup
import lang.TangentNeg

namespace ChordGroupNeg

open DetChain LibRing ChordThird ChordPoint ChordRat ChordNeg TangentThird TangentPoint TangentNeg ChordGroup

section
variable {R : Type} (K : CRing R)

theorem isz_neg (F : FD K) (a : R) : F.isz (K.neg a) = F.isz a := by
  cases h : F.isz a with
  | true =>
    have k := F.hz a h
    exact isz_of_zero K F _ (by rw [k]; lib_ring)
  | false =>
    cases h2 : F.isz (K.neg a) with
    | false => rfl
    | true =>
      have k := F.hz _ h2
      have e : a = K.neg (K.neg a) := by lib_ring
      have t : F.isz a = true := isz_of_zero K F a (by rw [e, k]; lib_ring)
      rw [h] at t
      exact Bool.noConfusion t

theorem inv_neg (F : FD K) (a : R) (h : F.isz a = false) : F.inv (K.neg a) = K.neg (F.inv a) := by
  have h' : F.isz (K.neg a) = false := by
    rw [isz_neg K F a]
    exact h
  have hd := F.hi a h
  have hd' := F.hi (K.neg a) h'
  have k0 : F.inv (K.neg a) = K.add (K.add (K.neg (F.inv a))
      (K.mul (F.inv (K.neg a)) (K.add K.one (K.neg (K.mul (F.inv a) a)))))
      (K.mul (F.inv a) (K.add K.one (K.neg (K.mul (F.inv (K.neg a)) (K.neg a))))) := by
    lib_ring
  rw [k0, hd, hd']
  lib_ring

/-- **−(P + Q) = (−P) + (−Q).** -/
theorem pneg_add (F : FD K) (a2 a4 : R) : ∀ P Q : Pt R,
    pneg K (padd K F a2 a4 P Q) = padd K F a2 a4 (pneg K P) (pneg K Q)
  | Pt.O, _ => rfl
  | Pt.A _ _, Pt.O => rfl
  | Pt.A x1 y1, Pt.A x2 y2 => by
    show pneg K (addA K F a2 a4 x1 y1 x2 y2) = addA K F a2 a4 x1 (K.neg y1) x2 (K.neg y2)
    unfold addA
    cases hx : F.isz (K.add x1 (K.neg x2)) with
    | false =>
      show Pt.A (x3 K (pp K a2 (slope K y1 y2 (F.inv (K.add x1 (K.neg x2))))) x1 x2)
          (K.neg (ySum K a2 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2)))))
        = Pt.A (x3 K (pp K a2 (slope K (K.neg y1) (K.neg y2) (F.inv (K.add x1 (K.neg x2))))) x1 x2)
          (ySum K a2 x1 (K.neg y1) x2 (K.neg y2) (F.inv (K.add x1 (K.neg x2))))
      rw [neg_x K a2 x1 y1 x2 y2, neg_y K a2 x1 y1 x2 y2]
    | true =>
      have e : K.add (K.neg y1) (K.neg y2) = K.neg (K.add y1 y2) := by lib_ring
      rw [e, isz_neg K F (K.add y1 y2)]
      cases hy : F.isz (K.add y1 y2) with
      | true => rfl
      | false =>
        rw [inv_neg K F (K.add y1 y2) hy]
        show Pt.A (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y2)))) x1)
            (K.neg (K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y2)))
              (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y2)))) x1))
              (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y2)))))))
          = Pt.A (x3t K (pp K a2 (tslope K a2 a4 x1 (K.neg (F.inv (K.add y1 y2))))) x1)
            (K.neg (K.add (K.mul (tslope K a2 a4 x1 (K.neg (F.inv (K.add y1 y2))))
              (x3t K (pp K a2 (tslope K a2 a4 x1 (K.neg (F.inv (K.add y1 y2))))) x1))
              (cs K x1 (K.neg y1) (tslope K a2 a4 x1 (K.neg (F.inv (K.add y1 y2)))))))
        rw [neg_y2 K a2 a4 x1 y1 (F.inv (K.add y1 y2)), neg_x2 K a2 a4 x1 (F.inv (K.add y1 y2))]

theorem assoc_O1 (F : FD K) (a2 a4 : R) (Q S : Pt R) :
    padd K F a2 a4 (padd K F a2 a4 Pt.O Q) S = padd K F a2 a4 Pt.O (padd K F a2 a4 Q S) := rfl

theorem assoc_O2 (F : FD K) (a2 a4 : R) (P S : Pt R) :
    padd K F a2 a4 (padd K F a2 a4 P Pt.O) S = padd K F a2 a4 P (padd K F a2 a4 Pt.O S) := by
  rw [add_O_r K F a2 a4 P]
  rfl

theorem assoc_O3 (F : FD K) (a2 a4 : R) (P Q : Pt R) :
    padd K F a2 a4 (padd K F a2 a4 P Q) Pt.O = padd K F a2 a4 P (padd K F a2 a4 Q Pt.O) := by
  rw [add_O_r K F a2 a4 (padd K F a2 a4 P Q), add_O_r K F a2 a4 Q]

end

end ChordGroupNeg

#print axioms ChordGroupNeg.isz_neg
#print axioms ChordGroupNeg.inv_neg
#print axioms ChordGroupNeg.pneg_add
#print axioms ChordGroupNeg.assoc_O1
#print axioms ChordGroupNeg.assoc_O2
#print axioms ChordGroupNeg.assoc_O3
