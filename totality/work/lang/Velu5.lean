/-
  lang/Velu5 — G4 (b2), E2-a first step: **the 5-isogeny 11a3 → 11a1 (Vélu)**. On E : y² + y = x³ − x² put
    D₂ = x²(x − 1)²,  D₃ = x³(x − 1)³,  g = (x − 1)³ + x³ + x³(x − 1),
    P = x D₂ + (x − 1)² + 2x²(x − 1) + x²,   Q = y D₃ − (2y + 1) g,
  i.e. X = P/D₂ = x + 1/x² + 2/(x − 1) + 1/(x − 1)², Y = Q/D₃ (Vélu's formulas for the kernel {O, (0, 0), (0, −1), (1, 0), (1, −1)}).
  Then Q² + Q D₃ = P³ − P² D₂ − 10 P D₂² − 20 D₂³ in every commutative ring, so (X, Y) lies on
  E′ : Y² + Y = X³ − X² − 10X − 20 (11a1) whenever x(x − 1) is invertible (D₃² = D₂³).
    quad_y   the y-part: with a = D₃ − 2g, (y a − g)² + (y a − g) D₃ = a²(y² + y) + g² − g D₃
    uni_x    the x-part: a²(x³ − x²) + g² − g D₃ = P³ − P² D₂ − 10 P D₂² − 20 D₂³
    velu     the two together on E
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace Velu5

variable {R : Type} (K : DetChain.CRing R)

def pP (x : R) : R := K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-2)) (x))) (K.mul (LibRing.castZ K (3)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-2)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 5))
def pD2 (x : R) : R := K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 2)) (K.mul (LibRing.castZ K (-2)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4))
def pD3 (x : R) : R := K.add (K.add (K.add (K.mul (LibRing.castZ K (-1)) (LibRing.pw K x 3)) (K.mul (LibRing.castZ K (3)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 6))
def pg (x : R) : R := K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (-1)) (K.one)) (K.mul (LibRing.castZ K (3)) (x))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4))

/-- the y-part, on atoms. -/
theorem quad_y (y a g D : R) (h : a = LibRing.sub K D (K.mul (LibRing.castZ K 2) g)) :
    K.add (K.mul (LibRing.sub K (K.mul y a) g) (LibRing.sub K (K.mul y a) g)) (K.mul (LibRing.sub K (K.mul y a) g) D)
      = K.add (K.mul (K.mul a a) (K.add (K.mul y y) y)) (LibRing.sub K (K.mul g g) (K.mul g D)) := by
  rw [h]
  lib_ring

theorem ex_a (x : R) : (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x))) = K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (2)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (6)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 6)) := by
  unfold pD3 pg
  lib_ring

theorem ex_P2 (x : R) : K.mul (pP K x) (pP K x) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-4)) (x))) (K.mul (LibRing.castZ K (4)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (6)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-16)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (10)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (5)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-12)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (10)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-4)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 10)) := by
  unfold pP
  lib_ring

theorem ex_P3 (x : R) : K.mul (K.mul (pP K x) (pP K x)) (pP K x) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (12)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-42)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (63)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-9)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-78)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (102)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-45)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-27)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (57)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-44)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (21)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  rw [ex_P2]
  unfold pP
  lib_ring

theorem ex_P2D2 (x : R) : K.mul (K.mul (pP K x) (pP K x)) (pD2 K x) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 2)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (13)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-24)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (48)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-31)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-12)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (39)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-36)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (19)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 14)) := by
  rw [ex_P2]
  unfold pD2
  lib_ring

theorem ex_D22 (x : R) : K.mul (pD2 K x) (pD2 K x) = K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4)) (K.mul (LibRing.castZ K (-4)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (6)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-4)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 8)) := by
  unfold pD2
  lib_ring

theorem ex_PD22 (x : R) : K.mul (pP K x) (K.mul (pD2 K x) (pD2 K x)) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (14)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-13)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-5)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (25)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-28)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 13)) := by
  rw [ex_D22]
  unfold pP
  lib_ring

theorem ex_D23 (x : R) : K.mul (K.mul (pD2 K x) (pD2 K x)) (pD2 K x) = K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 6)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 12)) := by
  rw [ex_D22]
  unfold pD2
  lib_ring

theorem ex_a2c (x : R) : K.mul (K.mul (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x))) (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x)))) (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2)) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (-4)) (LibRing.pw K x 2)) (K.mul (LibRing.castZ K (28)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-84)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (144)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-160)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (136)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-121)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (115)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-85)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (43)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-23)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  rw [ex_a]
  generalize hA : (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (2)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (6)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 6))) = A
  have e : K.mul A A = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (4)) (K.one)) (K.mul (LibRing.castZ K (-24)) (x))) (K.mul (LibRing.castZ K (60)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (-84)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (76)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-60)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (61)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-54)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (31)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-12)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 12)) := by rw [← hA]; lib_ring
  rw [e]
  lib_ring

theorem ex_g2 (x : R) : K.mul (pg K x) (pg K x) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (13)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-5)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (2)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 8)) := by
  unfold pg
  lib_ring

theorem ex_gD3 (x : R) : K.mul (pg K x) (pD3 K x) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 3)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (14)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-2)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 10)) := by
  unfold pg pD3
  lib_ring

theorem lhs_ex (x : R) : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (-4)) (LibRing.pw K x 2)) (K.mul (LibRing.castZ K (28)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-84)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (144)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-160)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (136)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-121)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (115)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-85)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (43)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-23)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15))) (LibRing.sub K (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (13)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-5)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (2)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 8))) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 3)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (14)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-2)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 10)))) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-65)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (129)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-145)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (124)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-117)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (117)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-86)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (43)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-23)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  lib_ring

theorem r_q1 (x : R) : LibRing.sub K (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (12)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-42)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (63)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-9)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-78)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (102)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-45)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-27)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (57)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-44)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (21)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15))) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 2)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (13)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-24)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (48)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-31)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-12)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (39)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-36)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (19)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 14))) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-55)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (69)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-126)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (133)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-33)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-66)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (93)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-63)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (27)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  lib_ring

theorem r_q2 (x : R) : K.mul (LibRing.castZ K 10) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (14)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-13)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-5)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (25)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-28)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 13))) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (10)) (LibRing.pw K x 4)) (K.mul (LibRing.castZ K (-60)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (140)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-130)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-50)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (250)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-280)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (170)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-60)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (10)) (LibRing.pw K x 13)) := by
  lib_ring

theorem r_q3 (x : R) : K.mul (LibRing.castZ K 20) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 6)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 12))) = K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (20)) (LibRing.pw K x 6)) (K.mul (LibRing.castZ K (-120)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (300)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-400)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (300)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-120)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (20)) (LibRing.pw K x 12)) := by
  lib_ring

theorem r_q4 (x : R) : LibRing.sub K (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-55)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (69)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-126)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (133)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-33)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-66)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (93)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-63)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (27)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15))) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (10)) (LibRing.pw K x 4)) (K.mul (LibRing.castZ K (-60)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (140)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-130)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-50)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (250)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-280)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (170)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-60)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (10)) (LibRing.pw K x 13))) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-65)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (129)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-125)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (4)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (183)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-283)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (214)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-77)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  lib_ring

theorem r_q5 (x : R) : LibRing.sub K (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-65)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (129)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-125)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (4)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (183)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-283)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (214)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-77)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-3)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15))) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (20)) (LibRing.pw K x 6)) (K.mul (LibRing.castZ K (-120)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (300)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-400)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (300)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-120)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (20)) (LibRing.pw K x 12))) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-65)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (129)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-145)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (124)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-117)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (117)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-86)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (43)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-23)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  lib_ring

theorem rhs_ex (x : R) : LibRing.sub K (LibRing.sub K (LibRing.sub K (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (12)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-42)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (63)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-9)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-78)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (102)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-45)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-27)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (57)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-44)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (21)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15))) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 2)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (13)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-24)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (48)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-31)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-12)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (39)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-36)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (19)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 14)))) (K.mul (LibRing.castZ K 10) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 4)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (14)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (-13)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-5)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (25)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-28)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 13))))) (K.mul (LibRing.castZ K 20) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 6)) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (-20)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (15)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (-6)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 12)))) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (1)) (K.one)) (K.mul (LibRing.castZ K (-6)) (x))) (K.mul (LibRing.castZ K (11)) (LibRing.pw K x 2))) (K.mul (LibRing.castZ K (7)) (LibRing.pw K x 3))) (K.mul (LibRing.castZ K (-65)) (LibRing.pw K x 4))) (K.mul (LibRing.castZ K (129)) (LibRing.pw K x 5))) (K.mul (LibRing.castZ K (-145)) (LibRing.pw K x 6))) (K.mul (LibRing.castZ K (124)) (LibRing.pw K x 7))) (K.mul (LibRing.castZ K (-117)) (LibRing.pw K x 8))) (K.mul (LibRing.castZ K (117)) (LibRing.pw K x 9))) (K.mul (LibRing.castZ K (-86)) (LibRing.pw K x 10))) (K.mul (LibRing.castZ K (43)) (LibRing.pw K x 11))) (K.mul (LibRing.castZ K (-23)) (LibRing.pw K x 12))) (K.mul (LibRing.castZ K (17)) (LibRing.pw K x 13))) (K.mul (LibRing.castZ K (-7)) (LibRing.pw K x 14))) (K.mul (LibRing.castZ K (1)) (LibRing.pw K x 15)) := by
  rw [r_q1, r_q2, r_q3, r_q4, r_q5]

/-- the x-part (degree 15 in x), from the expanded products. -/
theorem uni_x (x : R) :
    K.add (K.mul (K.mul (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x))) (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x))))
        (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2)))
      (LibRing.sub K (K.mul (pg K x) (pg K x)) (K.mul (pg K x) (pD3 K x)))
      = LibRing.sub K (LibRing.sub K (LibRing.sub K (LibRing.pw K (pP K x) 3) (K.mul (K.mul (pP K x) (pP K x)) (pD2 K x)))
          (K.mul (LibRing.castZ K 10) (K.mul (pP K x) (K.mul (pD2 K x) (pD2 K x)))))
          (K.mul (LibRing.castZ K 20) (LibRing.pw K (pD2 K x) 3)) := by
  have e3 : LibRing.pw K (pP K x) 3 = K.mul (K.mul (pP K x) (pP K x)) (pP K x) := by lib_ring
  have e4 : LibRing.pw K (pD2 K x) 3 = K.mul (K.mul (pD2 K x) (pD2 K x)) (pD2 K x) := by lib_ring
  rw [e3, e4, ex_a2c, ex_g2, ex_gD3, ex_P3, ex_P2D2, ex_PD22, ex_D23]
  exact (lhs_ex K x).trans (rhs_ex K x).symm

/-- **Vélu**: the image of a point of 11a3 satisfies the (cleared) equation of 11a1. -/
theorem velu (x y : R) (hE : K.add (K.mul y y) y = LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2)) :
    K.add (K.mul (LibRing.sub K (K.mul y (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x)))) (pg K x))
          (LibRing.sub K (K.mul y (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x)))) (pg K x)))
        (K.mul (LibRing.sub K (K.mul y (LibRing.sub K (pD3 K x) (K.mul (LibRing.castZ K 2) (pg K x)))) (pg K x)) (pD3 K x))
      = LibRing.sub K (LibRing.sub K (LibRing.sub K (LibRing.pw K (pP K x) 3) (K.mul (K.mul (pP K x) (pP K x)) (pD2 K x)))
          (K.mul (LibRing.castZ K 10) (K.mul (pP K x) (K.mul (pD2 K x) (pD2 K x)))))
          (K.mul (LibRing.castZ K 20) (LibRing.pw K (pD2 K x) 3)) := by
  rw [quad_y K y _ (pg K x) (pD3 K x) rfl, hE]
  exact uni_x K x

/-- D₃² = D₂³ (the weights match: X = P/D₂, Y = Q/D₃). -/
theorem weights (x : R) : K.mul (pD3 K x) (pD3 K x) = LibRing.pw K (pD2 K x) 3 := by
  unfold pD2 pD3
  lib_ring

end Velu5

#print axioms Velu5.pP
#print axioms Velu5.pD2
#print axioms Velu5.pD3
#print axioms Velu5.pg
#print axioms Velu5.quad_y
#print axioms Velu5.ex_a
#print axioms Velu5.ex_P2
#print axioms Velu5.ex_P3
#print axioms Velu5.ex_P2D2
#print axioms Velu5.ex_D22
#print axioms Velu5.ex_PD22
#print axioms Velu5.ex_D23
#print axioms Velu5.ex_a2c
#print axioms Velu5.ex_g2
#print axioms Velu5.ex_gD3
#print axioms Velu5.lhs_ex
#print axioms Velu5.r_q1
#print axioms Velu5.r_q2
#print axioms Velu5.r_q3
#print axioms Velu5.r_q4
#print axioms Velu5.r_q5
#print axioms Velu5.rhs_ex
#print axioms Velu5.uni_x
#print axioms Velu5.velu
#print axioms Velu5.weights
