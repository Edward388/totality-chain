/-
  lang/AssocYAff — LGL Shimura step, piece E10 (associativity of the chord law, y-coordinate, affine form). For points
  P_a, P_b, P_c of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative ring, in general position (inverses d of
  x_a − x_b, e of x(P_a + P_b) − x_c, d' of x_b − x_c, e' of x_a − x(P_b + P_c)), the chord sums of lang/ChordPoint and
  lang/ChordRat satisfy
      y((P_a + P_b) + P_c) = y(P_a + (P_b + P_c))                                                   (assoc_y)
  from the weighted identity lang/AssocYHom.assoc_y_hom through the bridges lang/ChordHom.hom_x, hom_y, hom_w; unlike
  lang/AssocY, no hypothesis beyond the four general-position inverses.
    q2, q3, m1, ra, rb, final_step_y, assoc_y
  Lean 4 core plus lang/AssocYHom; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.AssocYHom

namespace AssocYAff

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom AssocX AssocYHom

section
variable {R : Type} (K : CRing R)

theorem q2 : hsq K K.one = K.one := by
  unfold hsq
  lib_ring

theorem q3 : hcube K K.one = K.one := by
  unfold hcube
  lib_ring

theorem m1 : K.mul K.one K.one = K.one := by lib_ring

theorem ra (x : R) : K.mul x (hsq K K.one) = x := by
  rw [q2 K]
  lib_ring

theorem rb (y : R) : K.mul y (hcube K K.one) = y := by
  rw [q3 K]
  lib_ring

theorem final_step_y (X1 X2 W1 W2 v1 v2 : R) (hA : K.mul X1 (hcube K W2) = K.mul X2 (hcube K W1))
    (hw1 : K.mul W1 v1 = K.one) (hw2 : K.mul W2 v2 = K.one) : K.mul X1 (hcube K v1) = K.mul X2 (hcube K v2) := by
  have k1 : K.mul X1 (hcube K v1) = K.add (K.mul (K.mul (K.mul X1 (hcube K W2)) (hcube K v1)) (hcube K v2))
      (K.mul (K.mul X1 (hcube K v1)) (K.add K.one (K.neg (hcube K (K.mul W2 v2))))) := by
    unfold hcube
    lib_ring
  have k2 : K.mul (K.mul (K.mul X2 (hcube K W1)) (hcube K v1)) (hcube K v2)
      = K.mul (K.mul X2 (hcube K v2)) (hcube K (K.mul W1 v1)) := by
    unfold hcube
    lib_ring
  rw [k1, hA, k2, hw1, hw2]
  unfold hcube
  lib_ring

/-- **y((P_a + P_b) + P_c) = y(P_a + (P_b + P_c)).** -/
theorem assoc_y (xa xb xc ya yb yc a2 a4 a6 d e d' e' : R) (h1 : K.mul ya ya = gc K a2 a4 a6 xa)
    (h2 : K.mul yb yb = gc K a2 a4 a6 xb) (h3 : K.mul yc yc = gc K a2 a4 a6 xc)
    (hd : K.mul d (K.add xa (K.neg xb)) = K.one)
    (he : K.mul e (K.add (x3 K (pp K a2 (slope K ya yb d)) xa xb) (K.neg xc)) = K.one)
    (hd' : K.mul d' (K.add xb (K.neg xc)) = K.one)
    (he' : K.mul e' (K.add xa (K.neg (x3 K (pp K a2 (slope K yb yc d')) xb xc))) = K.one) :
    ySum K a2 (x3 K (pp K a2 (slope K ya yb d)) xa xb) (ySum K a2 xa ya xb yb d) xc yc e
      = ySum K a2 xa ya (x3 K (pp K a2 (slope K yb yc d')) xb xc) (ySum K a2 xb yb xc yc d') e' := by
  -- S = P_a + P_b
  have hdS : K.mul d (K.add (K.mul xa (hsq K K.one)) (K.neg (K.mul xb (hsq K K.one)))) = K.one := by
    rw [ra K xa, ra K xb]
    exact hd
  have hxS := hom_x K a2 xa ya K.one K.one xb yb K.one K.one d (m1 K) (m1 K) hdS
  have hyS := hom_y K a2 xa ya K.one K.one xb yb K.one K.one d (m1 K) (m1 K) hdS
  have hwS := hom_w K xa K.one K.one xb K.one K.one d (m1 K) (m1 K) hdS
  rw [ra K xa, ra K xb, rb K ya, rb K yb] at hxS
  rw [ra K xa, ra K xb, rb K ya, rb K yb] at hyS
  -- T = P_b + P_c
  have hdT : K.mul d' (K.add (K.mul xb (hsq K K.one)) (K.neg (K.mul xc (hsq K K.one)))) = K.one := by
    rw [ra K xb, ra K xc]
    exact hd'
  have hxT := hom_x K a2 xb yb K.one K.one xc yc K.one K.one d' (m1 K) (m1 K) hdT
  have hyT := hom_y K a2 xb yb K.one K.one xc yc K.one K.one d' (m1 K) (m1 K) hdT
  have hwT := hom_w K xb K.one K.one xc K.one K.one d' (m1 K) (m1 K) hdT
  rw [ra K xb, ra K xc, rb K yb, rb K yc] at hxT
  rw [ra K xb, ra K xc, rb K yb, rb K yc] at hyT
  -- R1 = S + P_c
  rw [hxS] at he
  have hvS : K.mul (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d)
      (hW K K.one K.one (hV K xa K.one xb K.one)) = K.one := by
    have c1 : K.mul (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) (hW K K.one K.one (hV K xa K.one xb K.one))
        = K.mul (hW K K.one K.one (hV K xa K.one xb K.one)) (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) := by
      lib_ring
    rw [c1]
    exact hwS
  have hdR1 : K.mul e (K.add (K.mul (addX K a2 xa ya K.one xb yb K.one) (hsq K (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d)))
      (K.neg (K.mul xc (hsq K K.one)))) = K.one := by
    rw [ra K xc]
    exact he
  have hwR1 := hom_w K (addX K a2 xa ya K.one xb yb K.one) (hW K K.one K.one (hV K xa K.one xb K.one))
    (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) xc K.one K.one e hvS (m1 K) hdR1
  have hyR1 := hom_y K a2 (addX K a2 xa ya K.one xb yb K.one) (addY K a2 xa ya K.one xb yb K.one)
    (hW K K.one K.one (hV K xa K.one xb K.one)) (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d) xc yc K.one K.one e
    hvS (m1 K) hdR1
  rw [ra K xc, rb K yc] at hyR1
  -- R2 = P_a + T
  rw [hxT] at he'
  have hvT : K.mul (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d')
      (hW K K.one K.one (hV K xb K.one xc K.one)) = K.one := by
    have c1 : K.mul (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d') (hW K K.one K.one (hV K xb K.one xc K.one))
        = K.mul (hW K K.one K.one (hV K xb K.one xc K.one)) (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d') := by
      lib_ring
    rw [c1]
    exact hwT
  have hdR2 : K.mul e' (K.add (K.mul xa (hsq K K.one))
      (K.neg (K.mul (addX K a2 xb yb K.one xc yc K.one) (hsq K (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d'))))) = K.one := by
    rw [ra K xa]
    exact he'
  have hwR2 := hom_w K xa K.one K.one (addX K a2 xb yb K.one xc yc K.one) (hW K K.one K.one (hV K xb K.one xc K.one))
    (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d') e' (m1 K) hvT hdR2
  have hyR2 := hom_y K a2 xa ya K.one K.one (addX K a2 xb yb K.one xc yc K.one) (addY K a2 xb yb K.one xc yc K.one)
    (hW K K.one K.one (hV K xb K.one xc K.one)) (K.mul (K.mul (hcube K K.one) (hcube K K.one)) d') e'
    (m1 K) hvT hdR2
  rw [ra K xa, rb K ya] at hyR2
  -- the goal in weighted coordinates
  rw [hyS, hxS, hyT, hxT, hyR1, hyR2]
  have hA : K.mul (addY K a2 (addX K a2 xa ya K.one xb yb K.one) (addY K a2 xa ya K.one xb yb K.one)
        (hW K K.one K.one (hV K xa K.one xb K.one)) xc yc K.one)
      (hcube K (hW K K.one (hW K K.one K.one (hV K xb K.one xc K.one))
        (hV K xa K.one (addX K a2 xb yb K.one xc yc K.one) (hW K K.one K.one (hV K xb K.one xc K.one)))))
      = K.mul (addY K a2 xa ya K.one (addX K a2 xb yb K.one xc yc K.one) (addY K a2 xb yb K.one xc yc K.one)
        (hW K K.one K.one (hV K xb K.one xc K.one)))
      (hcube K (hW K (hW K K.one K.one (hV K xa K.one xb K.one)) K.one
        (hV K (addX K a2 xa ya K.one xb yb K.one) (hW K K.one K.one (hV K xa K.one xb K.one)) xc K.one))) :=
    assoc_y_hom K xa xb xc ya yb yc a2 a4 a6 h1 h2 h3
  exact final_step_y K _ _ _ _ _ _ hA hwR1 hwR2

end

end AssocYAff

#print axioms AssocYAff.q2
#print axioms AssocYAff.q3
#print axioms AssocYAff.m1
#print axioms AssocYAff.ra
#print axioms AssocYAff.rb
#print axioms AssocYAff.final_step_y
#print axioms AssocYAff.assoc_y
