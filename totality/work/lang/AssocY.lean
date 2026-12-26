/-
  lang/AssocY — LGL Shimura step, piece E10 (associativity of the chord law, y-coordinate, reduced to the x-coordinate).
  With R_1 = (P_a + P_b) + P_c and R_2 = P_a + (P_b + P_c), x(R_1) = x(R_2) (lang/AssocXAff.assoc_x). Applying assoc_x
  once more to (P_a, P_b + P_c, −P_c) and the cancellations (P + Q) + (−Q) = P (lang/ChordCancel) gives
      x(R_1 + (−P_c)) = x(P_a + P_b) = x(R_2 + (−P_c)),
  and two points with the same x on the curve whose differences with −P_c have the same x coincide when 2 y_c is
  invertible (same_y): y(R_1) = y(R_2)                                                          (assoc_y)
  No new certificate is needed (the direct y cross identity has 48,192 terms, data/assoc/assoc_cert.py).
    sum_on, same_y, assoc_y
  Lean 4 core plus lang/AssocXAff, lang/ChordCancel, lang/ChordNeg; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.AssocXAff
import lang.ChordCancel
import lang.ChordNeg

namespace AssocY

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom ChordCancel ChordNeg AssocXAff

section
variable {R : Type} (K : CRing R)

/-- the chord sum lies on the curve. -/
theorem sum_on (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1) (h2 : K.mul y2 y2 = gc K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.mul (ySum K a2 x1 y1 x2 y2 d) (ySum K a2 x1 y1 x2 y2 d) = gc K a2 a4 a6 (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) :=
  neg_on K a2 a4 a6 _ _ (chord_point K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd)

/-- two points of the curve with the same x whose chords to −P_c give the same x are equal (2 y_c invertible). -/
theorem same_y (a2 a4 a6 X Y1 Y2 xc yc f1 f2 h : R) (hY1 : K.mul Y1 Y1 = gc K a2 a4 a6 X)
    (hY2 : K.mul Y2 Y2 = gc K a2 a4 a6 X) (hf1 : K.mul f1 (K.add X (K.neg xc)) = K.one)
    (hf2 : K.mul f2 (K.add X (K.neg xc)) = K.one) (hh : K.mul h (K.add yc yc) = K.one)
    (hAB : x3 K (pp K a2 (slope K Y1 (K.neg yc) f1)) X xc = x3 K (pp K a2 (slope K Y2 (K.neg yc) f2)) X xc) :
    Y1 = Y2 := by
  have e1 : K.mul (slope K Y1 (K.neg yc) f1) (slope K Y1 (K.neg yc) f1)
      = K.add (K.mul (slope K Y2 (K.neg yc) f2) (slope K Y2 (K.neg yc) f2))
          (K.add (x3 K (pp K a2 (slope K Y1 (K.neg yc) f1)) X xc) (K.neg (x3 K (pp K a2 (slope K Y2 (K.neg yc) f2)) X xc))) := by
    unfold x3 pp
    lib_ring
  rw [hAB] at e1
  have e2 : K.mul (slope K Y1 (K.neg yc) f1) (slope K Y1 (K.neg yc) f1)
      = K.mul (slope K Y2 (K.neg yc) f2) (slope K Y2 (K.neg yc) f2) := by
    rw [e1]
    lib_ring
  have q1 : K.mul (K.add Y1 yc) (K.add Y1 yc)
      = K.add (K.mul (K.mul (slope K Y1 (K.neg yc) f1) (slope K Y1 (K.neg yc) f1)) (K.mul (K.add X (K.neg xc)) (K.add X (K.neg xc))))
          (K.mul (K.mul (K.add Y1 yc) (K.add Y1 yc))
            (K.add K.one (K.neg (K.mul (K.mul f1 (K.add X (K.neg xc))) (K.mul f1 (K.add X (K.neg xc))))))) := by
    unfold slope
    lib_ring
  have q2 : K.mul (K.add Y2 yc) (K.add Y2 yc)
      = K.add (K.mul (K.mul (slope K Y2 (K.neg yc) f2) (slope K Y2 (K.neg yc) f2)) (K.mul (K.add X (K.neg xc)) (K.add X (K.neg xc))))
          (K.mul (K.mul (K.add Y2 yc) (K.add Y2 yc))
            (K.add K.one (K.neg (K.mul (K.mul f2 (K.add X (K.neg xc))) (K.mul f2 (K.add X (K.neg xc))))))) := by
    unfold slope
    lib_ring
  rw [hf1] at q1
  rw [hf2, ← e2] at q2
  have hs : K.mul (K.add Y1 yc) (K.add Y1 yc) = K.mul (K.add Y2 yc) (K.add Y2 yc) := by
    rw [q1, q2]
    lib_ring
  have k : Y1 = K.add Y2 (K.add (K.mul h (K.add (K.add (K.add (K.mul (K.add Y1 yc) (K.add Y1 yc))
      (K.neg (K.mul (K.add Y2 yc) (K.add Y2 yc)))) (K.neg (K.add (K.mul Y1 Y1) (K.neg (gc K a2 a4 a6 X)))))
      (K.add (K.mul Y2 Y2) (K.neg (gc K a2 a4 a6 X)))))
      (K.mul (K.add Y1 (K.neg Y2)) (K.add K.one (K.neg (K.mul h (K.add yc yc)))))) := by
    lib_ring
  rw [k, hs, hY1, hY2, hh]
  lib_ring

/-- **y((P_a + P_b) + P_c) = y(P_a + (P_b + P_c)).** -/
theorem assoc_y (xa xb xc ya yb yc a2 a4 a6 d e d' e' f1 f2 g h : R) (h1 : K.mul ya ya = gc K a2 a4 a6 xa)
    (h2 : K.mul yb yb = gc K a2 a4 a6 xb) (h3 : K.mul yc yc = gc K a2 a4 a6 xc)
    (hd : K.mul d (K.add xa (K.neg xb)) = K.one)
    (he : K.mul e (K.add (x3 K (pp K a2 (slope K ya yb d)) xa xb) (K.neg xc)) = K.one)
    (hd' : K.mul d' (K.add xb (K.neg xc)) = K.one)
    (he' : K.mul e' (K.add xa (K.neg (x3 K (pp K a2 (slope K yb yc d')) xb xc))) = K.one)
    (hf1 : K.mul f1 (K.add (x3 K (pp K a2 (slope K (ySum K a2 xa ya xb yb d) yc e)) (x3 K (pp K a2 (slope K ya yb d)) xa xb) xc) (K.neg xc)) = K.one)
    (hf2 : K.mul f2 (K.add (x3 K (pp K a2 (slope K ya (ySum K a2 xb yb xc yc d') e')) xa (x3 K (pp K a2 (slope K yb yc d')) xb xc)) (K.neg xc)) = K.one)
    (hg : K.mul g (K.add (x3 K (pp K a2 (slope K yb yc d')) xb xc) (K.neg xc)) = K.one)
    (hh : K.mul h (K.add yc yc) = K.one) :
    ySum K a2 (x3 K (pp K a2 (slope K ya yb d)) xa xb) (ySum K a2 xa ya xb yb d) xc yc e = ySum K a2 xa ya (x3 K (pp K a2 (slope K yb yc d')) xb xc) (ySum K a2 xb yb xc yc d') e' := by
  have hX := assoc_x K xa xb xc ya yb yc a2 a4 a6 d e d' e' h1 h2 h3 hd he hd' he'
  -- R_1 + (−P_c) = P_a + P_b
  have hc1 := cancel_x K a2 (x3 K (pp K a2 (slope K ya yb d)) xa xb) (ySum K a2 xa ya xb yb d) xc yc e f1 he hf1
  -- T + (−P_c) = P_b
  have hTx := cancel_x K a2 xb yb xc yc d' g hd' hg
  have hTy := cancel_y K a2 xb yb xc yc d' g hd' hg
  have hT : K.mul (ySum K a2 xb yb xc yc d') (ySum K a2 xb yb xc yc d') = gc K a2 a4 a6 (x3 K (pp K a2 (slope K yb yc d')) xb xc) := sum_on K a2 a4 a6 xb yb xc yc d' h2 h3 hd'
  have hnc : K.mul (K.neg yc) (K.neg yc) = gc K a2 a4 a6 xc := neg_on K a2 a4 a6 xc yc h3
  have hdd : K.mul d (K.add xa (K.neg (x3 K (pp K a2 (slope K (ySum K a2 xb yb xc yc d') (K.neg yc) g)) (x3 K (pp K a2 (slope K yb yc d')) xb xc) xc))) = K.one := by
    rw [hTx]
    exact hd
  -- assoc_x for (P_a, T, −P_c)
  have hR2 := assoc_x K xa (x3 K (pp K a2 (slope K yb yc d')) xb xc) xc ya (ySum K a2 xb yb xc yc d') (K.neg yc) a2 a4 a6 e' f2 g d h1 hT hnc he' hf2 hg hdd
  rw [hTy, hTx] at hR2
  -- both differences with −P_c have x = x(P_a + P_b)
  have hAB : x3 K (pp K a2 (slope K (ySum K a2 (x3 K (pp K a2 (slope K ya yb d)) xa xb) (ySum K a2 xa ya xb yb d) xc yc e) (K.neg yc) f1)) (x3 K (pp K a2 (slope K (ySum K a2 xa ya xb yb d) yc e)) (x3 K (pp K a2 (slope K ya yb d)) xa xb) xc) xc
      = x3 K (pp K a2 (slope K (ySum K a2 xa ya (x3 K (pp K a2 (slope K yb yc d')) xb xc) (ySum K a2 xb yb xc yc d') e') (K.neg yc) f2)) (x3 K (pp K a2 (slope K (ySum K a2 xa ya xb yb d) yc e)) (x3 K (pp K a2 (slope K ya yb d)) xa xb) xc) xc := by
    rw [hc1, hX, hR2]
  rw [← hX] at hf2
  have hY1 := sum_on K a2 a4 a6 (x3 K (pp K a2 (slope K ya yb d)) xa xb) (ySum K a2 xa ya xb yb d) xc yc e (sum_on K a2 a4 a6 xa ya xb yb d h1 h2 hd) h3 he
  have hY2 := sum_on K a2 a4 a6 xa ya (x3 K (pp K a2 (slope K yb yc d')) xb xc) (ySum K a2 xb yb xc yc d') e' h1 hT he'
  rw [← hX] at hY2
  exact same_y K a2 a4 a6 (x3 K (pp K a2 (slope K (ySum K a2 xa ya xb yb d) yc e)) (x3 K (pp K a2 (slope K ya yb d)) xa xb) xc) _ _ xc yc f1 f2 h hY1 hY2 hf1 hf2 hh hAB

end

end AssocY

#print axioms AssocY.sum_on
#print axioms AssocY.same_y
#print axioms AssocY.assoc_y
