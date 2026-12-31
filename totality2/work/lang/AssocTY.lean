/-
  lang/AssocTY — LGL Shimura step, piece E10 (associativity of the chord law, tangent case, y-coordinate). For P =
  (x_1, y_1), R = (x_3, y_3) on the curve, with R_1 = 2P + R and R_2 = P + (P + R), x(R_1) = x(R_2)
  (lang/AssocTXAff.assoc_tx); with Q = R + (−P),
      x(R_1 + (−P)) = x(2P + Q) = x(P + (P + Q)) = x(P + R) = x(R_2 + (−P))
  by lang/AssocXAff.assoc_x on (2P, R, −P), assoc_tx on (P, P, Q), the cancellation P + Q = R and (P + S) + (−P) = S
  (lang/ChordCancel with the swaps of lang/ChordSym); lang/AssocY.same_y (2 y_1 invertible) then gives
      y(2P + R) = y(P + (P + R))                                                                    (assoc_ty)
    sx, sy, nn, assoc_ty
  Lean 4 core plus lang/AssocTXAff, lang/AssocY, lang/ChordSym, lang/TangentPoint; proofs by hand, no axioms.
-/
import lang.AssocTXAff
import lang.AssocY
import lang.ChordSym

namespace AssocTY

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom ChordCancel ChordNeg ChordSym TangentThird TangentPoint
  AssocXAff AssocTXAff AssocY

section
variable {R : Type} (K : CRing R)

/-- the chord sum with the points swapped: x. -/
theorem sx (a2 xa ya xb yb d : R) :
    x3 K (pp K a2 (slope K yb ya (K.neg d))) xb xa = x3 K (pp K a2 (slope K ya yb d)) xa xb := by
  rw [slope_swap K ya yb d]
  exact x3_swap K _ xa xb

/-- the chord sum with the points swapped: y. -/
theorem sy (a2 xa ya xb yb d : R) (hd : K.mul d (K.add xa (K.neg xb)) = K.one) :
    ySum K a2 xb yb xa ya (K.neg d) = ySum K a2 xa ya xb yb d := by
  unfold ySum
  rw [slope_swap K ya yb d, x3_swap K (pp K a2 (slope K ya yb d)) xa xb, cs_swap K xa ya xb yb d hd]

theorem nn (y : R) : K.neg (K.neg y) = y := by lib_ring

/-- **y(2P + R) = y(P + (P + R)).** -/
theorem assoc_ty (x1 xc y1 yc a2 a4 a6 e d dd d2 f1 f2 g k q : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h3 : K.mul yc yc = gc K a2 a4 a6 xc) (he : K.mul e (K.add y1 y1) = K.one)
    (hd : K.mul d (K.add x1 (K.neg xc)) = K.one)
    (hdd : K.mul dd (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) (K.neg xc)) = K.one)
    (hd2 : K.mul d2 (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc d)) x1 xc))) = K.one)
    (hf1 : K.mul f1 (K.add (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) yc dd)) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) xc) (K.neg x1)) = K.one)
    (hf2 : K.mul f2 (K.add (x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc d) d2)) x1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc)) (K.neg x1)) = K.one)
    (hg : K.mul g (K.add xc (K.neg x1)) = K.one)
    (hk : K.mul k (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1))) = K.one)
    (hq : K.mul q (K.add x1 (K.neg (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1))) = K.one) :
    ySum K a2 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) xc yc dd = ySum K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) d2 := by
  have hX := assoc_tx K x1 xc y1 yc a2 a4 a6 e d dd d2 h1 h3 he hd hdd hd2
  have hD : K.mul (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) = gc K a2 a4 a6 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) :=
    neg_on K a2 a4 a6 _ _ (tangent_point K a2 a4 a6 x1 y1 e h1 he)
  have hn1 : K.mul (K.neg y1) (K.neg y1) = gc K a2 a4 a6 x1 := neg_on K a2 a4 a6 x1 y1 h1
  have hQ : K.mul (ySum K a2 xc yc x1 (K.neg y1) g) (ySum K a2 xc yc x1 (K.neg y1) g) = gc K a2 a4 a6 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) := sum_on K a2 a4 a6 xc yc x1 (K.neg y1) g h3 hn1 hg
  -- P + Q = R
  have hsw : K.mul (K.neg q) (K.add (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) (K.neg x1)) = K.one := swap_unit K x1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) q hq
  have cx := cancel_x K a2 xc yc x1 (K.neg y1) g (K.neg q) hg hsw
  have cy := cancel_y K a2 xc yc x1 (K.neg y1) g (K.neg q) hg hsw
  rw [nn K y1] at cx
  rw [nn K y1] at cy
  have xPQ : x3 K (pp K a2 (slope K y1 (ySum K a2 xc yc x1 (K.neg y1) g) q)) x1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) = xc := by
    rw [← sx K a2 x1 y1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) (ySum K a2 xc yc x1 (K.neg y1) g) q]
    exact cx
  have yPQ : ySum K a2 x1 y1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) (ySum K a2 xc yc x1 (K.neg y1) g) q = yc := by
    rw [← sy K a2 x1 y1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) (ySum K a2 xc yc x1 (K.neg y1) g) q hq]
    exact cy
  -- x(R_1 + (−P)) = x(2P + Q)
  have hA1 := assoc_x K (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) xc x1 (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) yc (K.neg y1) a2 a4 a6 dd f1 g k hD h3 hn1 hdd hf1 hg hk
  -- x(2P + Q) = x(P + (P + Q))
  have hdPQ : K.mul d (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 (ySum K a2 xc yc x1 (K.neg y1) g) q)) x1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1)))) = K.one := by
    rw [xPQ]
    exact hd
  have hTA := assoc_tx K x1 (x3 K (pp K a2 (slope K yc (K.neg y1) g)) xc x1) y1 (ySum K a2 xc yc x1 (K.neg y1) g) a2 a4 a6 e q k d h1 hQ he hq hk hdPQ
  -- x(R_2 + (−P)) = x(P + R)
  have hsw2 : K.mul (K.neg d2) (K.add (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (K.neg x1)) = K.one := swap_unit K x1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) d2 hd2
  have hf2s : K.mul f2 (K.add (x3 K (pp K a2 (slope K (ySum K a2 x1 y1 xc yc d) y1 (K.neg d2))) (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) x1) (K.neg x1)) = K.one := by
    rw [sx K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) d2]
    exact hf2
  have c2 := cancel_x K a2 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) x1 y1 (K.neg d2) f2 hsw2 hf2s
  rw [sy K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) d2 hd2, sx K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) d2] at c2
  -- both differences with −P have x = x(P + R)
  have hAB : x3 K (pp K a2 (slope K (ySum K a2 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) xc yc dd) (K.neg y1) f1)) (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) yc dd)) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) xc) x1
      = x3 K (pp K a2 (slope K (ySum K a2 x1 y1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) d2) (K.neg y1) f2)) (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) yc dd)) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) xc) x1 := by
    rw [hA1, hTA, yPQ, xPQ, hX, c2]
  have hY1 := sum_on K a2 a4 a6 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) xc yc dd hD h3 hdd
  have hY2 := sum_on K a2 a4 a6 x1 y1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) (ySum K a2 x1 y1 xc yc d) d2 h1 (sum_on K a2 a4 a6 x1 y1 xc yc d h1 h3 hd) hd2
  rw [← hX] at hY2
  rw [← hX] at hf2
  exact same_y K a2 a4 a6 (x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) yc dd)) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) xc) _ _ x1 y1 f1 f2 e hY1 hY2 hf1 hf2 he hAB

end

end AssocTY

#print axioms AssocTY.sx
#print axioms AssocTY.sy
#print axioms AssocTY.nn
#print axioms AssocTY.assoc_ty
