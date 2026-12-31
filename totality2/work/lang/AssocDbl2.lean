/-
  lang/AssocDbl2 — LGL Shimura step, piece E10 (associativity of the chord law, the position R = 2P of the tangent case,
  affine form). For a point P = (x_1, y_1) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative ring, with
  S = 2P = (xS, yS) (lang/TangentPoint, lang/TangentCancel; e (2 y_1) = 1), an inverse e2 of 2 yS, an inverse d of
  x_1 − xS and an inverse d2 of x_1 − x(P + S):
      x(2P + 2P) = x(P + (P + 2P)),  y(2P + 2P) = y(P + (P + 2P))                         (x_two_two, y_two_two)
  from the weighted identities lang/AssocDbl2X.x_two_two_hom and lang/AssocDbl2Y.y_two_two_hom through the bridges
  lang/TangentHom (thom_x, thom_y, thom_w) and lang/ChordHom (hom_x, hom_y, hom_w).
    xS, yS, x_two_two, y_two_two
  Lean 4 core plus lang/AssocDbl2Y, lang/AssocTXAff, lang/AssocYAff, lang/TangentCancel; proofs by hand (rewriting,
  lib_ring), no axioms.
-/
import lang.AssocDbl2Y
import lang.AssocTXAff
import lang.AssocYAff
import lang.TangentCancel

namespace AssocDbl2

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom TangentThird TangentPoint TangentHom TangentCancel

section
variable {R : Type} (K : CRing R)

/-- S = 2P (affine). -/
def xS (a2 a4 x1 e : R) : R := x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1
def yS (a2 a4 x1 y1 e : R) : R := yD K a2 x1 y1 (tslope K a2 a4 x1 e)

/-- **x(2P + 2P) = x(P + (P + 2P)).** -/
theorem x_two_two (x1 y1 a2 a4 a6 e e2 d d2 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (he : K.mul e (K.add y1 y1) = K.one)
    (he2 : K.mul e2 (K.add (yS K a2 a4 x1 y1 e) (yS K a2 a4 x1 y1 e)) = K.one)
    (hd : K.mul d (K.add x1 (K.neg (xS K a2 a4 x1 e))) = K.one)
    (hd2 : K.mul d2 (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 (yS K a2 a4 x1 y1 e) d)) x1 (xS K a2 a4 x1 e)))) = K.one) :
    x3t K (pp K a2 (tslope K a2 a4 (xS K a2 a4 x1 e) e2)) (xS K a2 a4 x1 e)
      = x3 K (pp K a2 (slope K y1 (ySum K a2 x1 y1 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) d) d2)) x1
          (x3 K (pp K a2 (slope K y1 (yS K a2 a4 x1 y1 e) d)) x1 (xS K a2 a4 x1 e)) := by
  unfold xS at hd
  unfold yS yD at he2
  unfold xS yS yD at hd2 ⊢
  -- S = 2P
  have heW : K.mul e (K.add (K.mul y1 (hcube K K.one)) (K.mul y1 (hcube K K.one))) = K.one := by
    rw [AssocXAff.rb K y1]
    exact he
  have hxS := thom_x K a2 a4 x1 y1 K.one K.one e (AssocXAff.m1 K) heW
  have hyS := thom_y K a2 a4 x1 y1 K.one K.one e (AssocXAff.m1 K) heW
  have hwS := thom_w K y1 K.one K.one e (AssocXAff.m1 K) heW
  rw [AssocXAff.ra K x1] at hxS
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hyS
  have hvS : K.mul (K.mul (hsq K (hsq K K.one)) e) (tW K y1 K.one) = K.one := by
    have c1 : K.mul (K.mul (hsq K (hsq K K.one)) e) (tW K y1 K.one) = K.mul (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) := by lib_ring
    rw [c1]
    exact hwS
  rw [hyS] at he2 hd2
  rw [hxS] at hd hd2
  -- D = 2S
  have hxD := thom_x K a2 a4 (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) e2 hvS he2
  have hyD := thom_y K a2 a4 (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) e2 hvS he2
  have hwD := thom_w K (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) e2 hvS he2
  -- T = P + S
  have hdT : K.mul d (K.add (K.mul x1 (hsq K K.one)) (K.neg (K.mul (dblX K a2 a4 x1 y1 K.one) (hsq K (K.mul (hsq K (hsq K K.one)) e))))) = K.one := by
    rw [AssocXAff.ra K x1]
    exact hd
  have hxT := hom_x K a2 x1 y1 K.one K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) d (AssocXAff.m1 K) hvS hdT
  have hyT := hom_y K a2 x1 y1 K.one K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) d (AssocXAff.m1 K) hvS hdT
  have hwT := hom_w K x1 K.one K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) d (AssocXAff.m1 K) hvS hdT
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hxT
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hyT
  rw [hxT] at hd2
  -- R_2 = P + T
  have hvT : K.mul (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) = K.one := by
    have c1 : K.mul (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) = K.mul (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) := by lib_ring
    rw [c1]
    exact hwT
  have hdR : K.mul d2 (K.add (K.mul x1 (hsq K K.one)) (K.neg (K.mul (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hsq K (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d))))) = K.one := by
    rw [AssocXAff.ra K x1]
    exact hd2
  have hxR := hom_x K a2 x1 y1 K.one K.one (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (addY K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) d2 (AssocXAff.m1 K) hvT hdR
  have hyR := hom_y K a2 x1 y1 K.one K.one (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (addY K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) d2 (AssocXAff.m1 K) hvT hdR
  have hwR := hom_w K x1 K.one K.one (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) d2 (AssocXAff.m1 K) hvT hdR
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hxR
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hyR
  rw [hyS, hxS, hxD, hyT, hxT, hxR]
  exact AssocXAff.final_step K _ _ _ _ _ _ (AssocDbl2X.x_two_two_hom K x1 y1 a2 a4 a6 h1) hwD hwR

/-- **y(2P + 2P) = y(P + (P + 2P)).** -/
theorem y_two_two (x1 y1 a2 a4 e e2 d d2 : R)
    (he : K.mul e (K.add y1 y1) = K.one)
    (he2 : K.mul e2 (K.add (yS K a2 a4 x1 y1 e) (yS K a2 a4 x1 y1 e)) = K.one)
    (hd : K.mul d (K.add x1 (K.neg (xS K a2 a4 x1 e))) = K.one)
    (hd2 : K.mul d2 (K.add x1 (K.neg (x3 K (pp K a2 (slope K y1 (yS K a2 a4 x1 y1 e) d)) x1 (xS K a2 a4 x1 e)))) = K.one) :
    yD K a2 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) (tslope K a2 a4 (xS K a2 a4 x1 e) e2)
      = ySum K a2 x1 y1 (x3 K (pp K a2 (slope K y1 (yS K a2 a4 x1 y1 e) d)) x1 (xS K a2 a4 x1 e))
          (ySum K a2 x1 y1 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) d) d2 := by
  unfold xS at hd
  unfold yS yD at he2
  unfold xS yS yD at hd2 ⊢
  -- S = 2P
  have heW : K.mul e (K.add (K.mul y1 (hcube K K.one)) (K.mul y1 (hcube K K.one))) = K.one := by
    rw [AssocXAff.rb K y1]
    exact he
  have hxS := thom_x K a2 a4 x1 y1 K.one K.one e (AssocXAff.m1 K) heW
  have hyS := thom_y K a2 a4 x1 y1 K.one K.one e (AssocXAff.m1 K) heW
  have hwS := thom_w K y1 K.one K.one e (AssocXAff.m1 K) heW
  rw [AssocXAff.ra K x1] at hxS
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hyS
  have hvS : K.mul (K.mul (hsq K (hsq K K.one)) e) (tW K y1 K.one) = K.one := by
    have c1 : K.mul (K.mul (hsq K (hsq K K.one)) e) (tW K y1 K.one) = K.mul (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) := by lib_ring
    rw [c1]
    exact hwS
  rw [hyS] at he2 hd2
  rw [hxS] at hd hd2
  -- D = 2S
  have hxD := thom_x K a2 a4 (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) e2 hvS he2
  have hyD := thom_y K a2 a4 (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) e2 hvS he2
  have hwD := thom_w K (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) e2 hvS he2
  -- T = P + S
  have hdT : K.mul d (K.add (K.mul x1 (hsq K K.one)) (K.neg (K.mul (dblX K a2 a4 x1 y1 K.one) (hsq K (K.mul (hsq K (hsq K K.one)) e))))) = K.one := by
    rw [AssocXAff.ra K x1]
    exact hd
  have hxT := hom_x K a2 x1 y1 K.one K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) d (AssocXAff.m1 K) hvS hdT
  have hyT := hom_y K a2 x1 y1 K.one K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) d (AssocXAff.m1 K) hvS hdT
  have hwT := hom_w K x1 K.one K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one) (K.mul (hsq K (hsq K K.one)) e) d (AssocXAff.m1 K) hvS hdT
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hxT
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hyT
  rw [hxT] at hd2
  -- R_2 = P + T
  have hvT : K.mul (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) = K.one := by
    have c1 : K.mul (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) = K.mul (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) := by lib_ring
    rw [c1]
    exact hwT
  have hdR : K.mul d2 (K.add (K.mul x1 (hsq K K.one)) (K.neg (K.mul (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hsq K (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d))))) = K.one := by
    rw [AssocXAff.ra K x1]
    exact hd2
  have hxR := hom_x K a2 x1 y1 K.one K.one (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (addY K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) d2 (AssocXAff.m1 K) hvT hdR
  have hyR := hom_y K a2 x1 y1 K.one K.one (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (addY K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) d2 (AssocXAff.m1 K) hvT hdR
  have hwR := hom_w K x1 K.one K.one (addX K a2 x1 y1 K.one (dblX K a2 a4 x1 y1 K.one) (dblY K a2 a4 x1 y1 K.one) (tW K y1 K.one)) (hW K K.one (tW K y1 K.one) (hV K x1 K.one (dblX K a2 a4 x1 y1 K.one) (tW K y1 K.one))) (K.mul (K.mul (hcube K K.one) (hcube K (K.mul (hsq K (hsq K K.one)) e))) d) d2 (AssocXAff.m1 K) hvT hdR
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hxR
  rw [AssocXAff.ra K x1, AssocXAff.rb K y1] at hyR
  rw [hyS, hxS, hyD, hyT, hxT, hyR]
  exact AssocYAff.final_step_y K _ _ _ _ _ _ (AssocDbl2Y.y_two_two_hom K x1 y1 a2 a4) hwD hwR

end

end AssocDbl2

#print axioms AssocDbl2.xS
#print axioms AssocDbl2.yS
#print axioms AssocDbl2.x_two_two
#print axioms AssocDbl2.y_two_two
