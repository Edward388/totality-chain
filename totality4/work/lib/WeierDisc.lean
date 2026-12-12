/-
  lib/WeierDisc.lean — T46 shared library, cycle 807 (G713b): 1728Δ = c₄³ − c₆² (general Weierstrass form, any commutative ring).

    disc_b     4b₈ = b₂b₆ − b₄² ⇒ 1728Δ = c₄³ − c₆²   (over b atoms; via lib_ringz, 1728Δ − (c₄³ − c₆²) = −432b₂²(4b₈ − b₂b₆ + b₄²))
    disc_rel   1728Δ(a) = c₄(a)³ − c₆(a)²
  Lean 4 core only, no axioms.
-/
import lib.RingZ
import lib.WeierInv
import lib.LinComb

namespace LibWeierDisc
open DetChain LibRing LibWeierInv

variable {R : Type} (K : CRing R)

/-- **Discriminant relation over b atoms.** -/
theorem disc_b (b2 b4 b6 b8 : R)
    (h : K.mul (castN K 4) b8 = K.add (K.mul b2 b6) (K.neg (K.mul b4 b4))) :
    K.mul (castN K 1728) (Dlb K b2 b4 b6 b8)
      = K.add (K.mul (K.mul (c4b K b2 b4) (c4b K b2 b4)) (c4b K b2 b4)) (K.neg (K.mul (c6b K b2 b4 b6) (c6b K b2 b4 b6))) := by
  have key : sub K (K.mul (castN K 1728) (Dlb K b2 b4 b6 b8))
      (K.add (K.mul (K.mul (c4b K b2 b4) (c4b K b2 b4)) (c4b K b2 b4)) (K.neg (K.mul (c6b K b2 b4 b6) (c6b K b2 b4 b6))))
      = K.mul (K.neg (K.mul (castN K 432) (K.mul b2 b2))) (sub K (K.mul (castN K 4) b8) (K.add (K.mul b2 b6) (K.neg (K.mul b4 b4)))) := by
    unfold Dlb c4b c6b; lib_ringz
  refine LibLC.close K _ _ _ key ?_
  rw [LibLC.sub_zero_of K h]; lib_ring

/-- **1728Δ = c₄³ − c₆².** -/
theorem disc_rel (a1 a2 a3 a4 a6 : R) :
    K.mul (castN K 1728) (Dl K a1 a2 a3 a4 a6)
      = K.add (K.mul (K.mul (C4 K a1 a2 a3 a4) (C4 K a1 a2 a3 a4)) (C4 K a1 a2 a3 a4))
          (K.neg (K.mul (C6 K a1 a2 a3 a4 a6) (C6 K a1 a2 a3 a4 a6))) :=
  disc_b K _ _ _ _ (b8_rel K a1 a2 a3 a4 a6)

end LibWeierDisc

#print axioms LibWeierDisc.disc_b
#print axioms LibWeierDisc.disc_rel
