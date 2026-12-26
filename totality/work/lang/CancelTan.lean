/-
  lang/CancelTan — LGL Shimura step, piece E10 (toward assoc_all, step C1 continued: the cancellation law
  (P + Q) + (−Q) = P when the chord through P, Q is tangent at Q). For affine P = (x_1, y_1), Q = (x_2, y_2) on the curve
  with x_1 ≠ x_2 and x(P + Q) = x_2, the sum is P + Q = −Q (sum_negq: the line through Q gives y = −y_2), and when
  2 y_2 ≠ 0 the doubling of −Q has slope −m and lands on P (lang/ChordTan.tan_slope, tan_x):
      (P + Q) + (−Q) = (−Q) + (−Q) = P                                                              (cancel_tan)
    sum_negq, cancel_tan
  Lean 4 core plus lang/CancelAll, lang/ChordGroupNeg, lang/ChordTan; proofs by hand (lib_ring), no axioms.
-/
import lang.CancelAll
import lang.ChordGroupNeg
import lang.ChordTan

namespace CancelTan

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup AssocGP

section
variable {R : Type} (K : CRing R)

/-- when the third point of the chord has x = x_2, the chord sum is (x_2, −y_2). -/
theorem sum_negq (a2 x1 y1 x2 y2 d : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one)
    (hx : x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = x2) :
    ySum K a2 x1 y1 x2 y2 d = K.neg y2 := by
  unfold ySum
  rw [hx, on_line2 K x1 y1 x2 y2 d hd]

/-- **(P + Q) + (−Q) = P** when the chord through P, Q is tangent at Q and 2 y_Q ≠ 0. -/
theorem cancel_tan (F : FD K) (a2 a4 a6 x1 y1 x2 y2 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x2) (h12 : F.isz (K.add x1 (K.neg x2)) = false)
    (hS : F.isz (K.add (x3 K (pp K a2 (slope K y1 y2 (F.inv (K.add x1 (K.neg x2))))) x1 x2) (K.neg x2)) = true)
    (h2y : F.isz (K.add y2 y2) = false) :
    padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x2 y2)) (pneg K (Pt.A x2 y2)) = Pt.A x1 y1 := by
  rw [sum_chord K F a2 a4 x1 y1 x2 y2 h12]
  have hd := F.hi _ h12
  generalize F.inv (K.add x1 (K.neg x2)) = d at hd hS ⊢
  have hx : x3 K (pp K a2 (slope K y1 y2 d)) x1 x2 = x2 := eq_of_isz K F _ _ hS
  have hyS := sum_negq K a2 x1 y1 x2 y2 d hd hx
  show padd K F a2 a4 (Pt.A (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (ySum K a2 x1 y1 x2 y2 d)) (Pt.A x2 (K.neg y2))
    = Pt.A x1 y1
  rw [hyS, hx]
  show addA K F a2 a4 x2 (K.neg y2) x2 (K.neg y2) = Pt.A x1 y1
  unfold addA
  have z : F.isz (K.add x2 (K.neg x2)) = true := isz_of_zero K F _ (by lib_ring)
  rw [z]
  have nz : F.isz (K.add (K.neg y2) (K.neg y2)) = false := by
    have e : K.add (K.neg y2) (K.neg y2) = K.neg (K.add y2 y2) := by lib_ring
    rw [e, ChordGroupNeg.isz_neg K F]
    exact h2y
  rw [nz]
  show tanP K a2 a4 x2 (K.neg y2) (F.inv (K.add (K.neg y2) (K.neg y2))) = Pt.A x1 y1
  have he := F.hi _ nz
  generalize F.inv (K.add (K.neg y2) (K.neg y2)) = e at he ⊢
  have he2 : K.mul (K.neg e) (K.add y2 y2) = K.one := by
    have k : K.mul (K.neg e) (K.add y2 y2) = K.mul e (K.add (K.neg y2) (K.neg y2)) := by lib_ring
    rw [k, he]
  have ts := ChordTan.tan_slope K a2 a4 a6 x1 y1 x2 y2 d (K.neg e) h1 h2 hd hx he2
  have hts : tslope K a2 a4 x2 e = K.neg (slope K y1 y2 d) := by
    rw [ts]
    unfold tslope
    lib_ring
  have hX : x3t K (pp K a2 (K.neg (slope K y1 y2 d))) x2 = x1 := by
    have k : x3t K (pp K a2 (K.neg (slope K y1 y2 d))) x2 = x3t K (pp K a2 (slope K y1 y2 d)) x2 := by
      unfold x3t pp
      lib_ring
    rw [k]
    exact ChordTan.tan_x K a2 x1 y1 x2 y2 d hx
  unfold tanP
  rw [hts, hX]
  have L2 := on_line2 K x1 y1 x2 y2 d hd
  have k : K.neg (K.add (K.mul (K.neg (slope K y1 y2 d)) x1) (cs K x2 (K.neg y2) (K.neg (slope K y1 y2 d))))
      = K.add y1 (K.add y2 (K.neg (K.add (K.mul (slope K y1 y2 d) x2) (cs K x1 y1 (slope K y1 y2 d))))) := by
    unfold cs
    lib_ring
  rw [k, L2]
  have k2 : K.add y1 (K.add y2 (K.neg y2)) = y1 := by lib_ring
  rw [k2]

end

end CancelTan

#print axioms CancelTan.sum_negq
#print axioms CancelTan.cancel_tan
