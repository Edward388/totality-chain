/-
  lang/AssocTXAff — LGL Shimura step, piece E10 (associativity of the chord law, tangent case, x-coordinate, affine
  form). For points P = (x_1, y_1), R = (x_3, y_3) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative ring, with
  e (2 y_1) = 1 (the doubled point 2P of lang/TangentPoint), d (x_1 − x_3) = 1, an inverse dd of x(2P) − x_3 and an
  inverse d2 of x_1 − x(P + R),
      x(2P + R) = x(P + (P + R))                                                                   (assoc_tx)
  from lang/AssocTX.assoc_tx_hom through lang/TangentHom (thom_x, thom_y, thom_w) and lang/ChordHom (hom_x, hom_y,
  hom_w).
    assoc_tx
  Lean 4 core plus lang/AssocTX and lang/AssocXAff; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.AssocTX
import lang.AssocXAff

namespace AssocTXAff

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom TangentThird TangentPoint TangentHom AssocTX AssocXAff

section
variable {R : Type} (K : CRing R)

/-- **x(2P + R) = x(P + (P + R)).** -/
theorem assoc_tx (x1 xc y1 yc a2 a4 a6 e d dd d2 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h3 : K.mul yc yc = gc K a2 a4 a6 xc) (he : K.mul e (K.add y1 y1) = K.one)
    (hd : K.mul d (K.add x1 (K.neg xc)) = K.one)
    (hdd : K.mul dd (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) (K.neg xc)) = K.one)
    (hd2 : K.mul d2 (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 yc d)) x1 xc))) = K.one) :
    x3 K (pp K a2 (slope K (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))) yc dd)) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) xc
      = x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 xc yc d) d2)) x1 (x3 K (pp K a2 (slope K y1 yc d)) x1 xc) := by
  -- D = 2 P
  have heW : K.mul e (K.add (K.mul y1 (hcube K K.one)) (K.mul y1 (hcube K K.one))) = K.one := by
    rw [rb K y1]
    exact he
  have hxD := thom_x K a2 a4 x1 y1 K.one K.one e (m1 K) heW
  have hyD := thom_y K a2 a4 x1 y1 K.one K.one e (m1 K) heW
  have hwD := thom_w K y1 K.one K.one e (m1 K) heW
  rw [ra K x1] at hxD
  rw [ra K x1, rb K y1] at hyD
  have hvD : K.mul (K.mul (hsq K (hsq K K.one)) e) (tW K y1 K.one) = K.one := by
    have c1 : K.mul (K.mul (hsq K (hsq K K.one)) e) (tW K y1 K.one) = K.mul (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) := by lib_ring
    rw [c1]
    exact hwD
  -- T = P + R
  have hdT : K.mul d (K.add (K.mul x1 (hsq K K.one)) (K.neg (K.mul xc (hsq K K.one)))) = K.one := by
    rw [ra K x1, ra K xc]
    exact hd
  have hxT := hom_x K a2 x1 y1 K.one K.one xc yc K.one K.one d (m1 K) (m1 K) hdT
  have hyT := hom_y K a2 x1 y1 K.one K.one xc yc K.one K.one d (m1 K) (m1 K) hdT
  have hwT := hom_w K x1 K.one K.one xc K.one K.one d (m1 K) (m1 K) hdT
  rw [ra K x1, ra K xc, rb K y1, rb K yc] at hxT
  rw [ra K x1, ra K xc, rb K y1, rb K yc] at hyT
  -- R_1 = D + R
  rw [hxD] at hdd
  have hdR1 : K.mul dd (K.add (K.mul (dblX K a2 a4 x1 y1 K.one) (hsq K (K.mul (hsq K (hsq K K.one)) e))) (K.neg (K.mul xc (hsq K K.one)))) = K.one := by
    rw [ra K xc]
    exact hdd
  have hxR1 := hom_x K a2 (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) xc yc K.one K.one dd
    hvD (m1 K) hdR1
  have hwR1 := hom_w K (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) xc K.one K.one dd hvD (m1 K) hdR1
  rw [ra K xc, rb K yc] at hxR1
  -- R_2 = P + T
  rw [hxT] at hd2
  have hvT : K.mul (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) (hW K K.one K.one (hV K x1 K.one xc K.one)) = K.one := by
    have c1 : K.mul (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) (hW K K.one K.one (hV K x1 K.one xc K.one))
        = K.mul (hW K K.one K.one (hV K x1 K.one xc K.one)) (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) := by lib_ring
    rw [c1]
    exact hwT
  have hdR2 : K.mul d2 (K.add (K.mul x1 (hsq K K.one))
      (K.neg (K.mul (addX K a2 x1 y1 K.one xc yc K.one) (hsq K (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d))))) = K.one := by
    rw [ra K x1]
    exact hd2
  have hxR2 := hom_x K a2 x1 y1 K.one K.one (addX K a2 x1 y1 K.one xc yc K.one) (addY K a2 x1 y1 K.one xc yc K.one)
    (hW K K.one K.one (hV K x1 K.one xc K.one)) (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) d2 (m1 K) hvT hdR2
  have hwR2 := hom_w K x1 K.one K.one (addX K a2 x1 y1 K.one xc yc K.one) (hW K K.one K.one (hV K x1 K.one xc K.one))
    (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) d2 (m1 K) hvT hdR2
  rw [ra K x1, rb K y1] at hxR2
  -- the goal in weighted coordinates
  rw [hyD, hxD, hyT, hxT, hxR1, hxR2]
  have hA : K.mul (addX K a2 (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) xc yc K.one)
      (hsq K (hW K K.one (hW K K.one K.one (hV K x1 K.one xc K.one))
        (hV K x1 K.one (addX K a2 x1 y1 K.one xc yc K.one) (hW K K.one K.one (hV K x1 K.one xc K.one)))))
      = K.mul (addX K a2 x1 y1 K.one (addX K a2 x1 y1 K.one xc yc K.one) (addY K a2 x1 y1 K.one xc yc K.one)
        (hW K K.one K.one (hV K x1 K.one xc K.one)))
      (hsq K (hW K (tW K y1 K.one) K.one (hV K (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one) xc K.one))) :=
    assoc_tx_hom K x1 xc y1 yc a2 a4 a6 h1 h3
  exact final_step K _ _ _ _ _ _ hA hwR1 hwR2

end

end AssocTXAff

#print axioms AssocTXAff.assoc_tx
