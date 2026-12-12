/-
  lang/VeluInvY — G4 (b2), E2-a1: **Vélu's Y is invariant under τ = (· + T)** on 11a3 : y² + y = x³ − x², T = (0, 0).
  With u x = 1, v (x − 1) = 1, τP = (−y u², y² u³ − 1), and the inverse atoms −x² a (a y = 1), −x² b (b (y + x²) = 1) of
  τP's x and x − 1:
    Y(y² u³ − 1, −x² a, −x² b) = Y(y, u, v)        Y(y, u, v) = y − (2y + 1)(u³ + v³ + v²)   (Vélu's Y, lang/Velu5)
  Certificate: D Δ = G(u x, v (x − 1), a y, b (y + x²)), D = x³(x − 1)³y³(y + x²)³ (factors as atoms), cleared numerator
  q · (y² + y − x³ + x²) (q: 35 terms, coefficients ≤ 11), D · u³v³a³b³ = 1.  With lang/VeluInv (X) the Vélu map is τ-invariant.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.VeluInv

namespace VeluInvY

variable {R : Type} (K : DetChain.CRing R)

/-- Vélu's Y with inverse atoms u = 1/x, v = 1/(x − 1). -/
def vY (y u v : R) : R :=
  LibRing.sub K y (K.mul (K.add (K.mul (LibRing.castZ K 2) y) K.one)
    (K.add (K.add (LibRing.pw K u 3) (LibRing.pw K v 3)) (K.mul v v)))

theorem clear (x y u v a b m s : R) :
    K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 3) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (s) 3)) (LibRing.sub K (vY K (LibRing.sub K (K.mul (K.mul y y) (LibRing.pw K u 3)) K.one) (K.neg (K.mul (K.mul x x) a)) (K.neg (K.mul (K.mul x x) b))) (vY K y u v))
      = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.mul u x) 3)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 5)) (LibRing.pw K (s) 3)) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 3)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.mul u x) 3)) (LibRing.pw K (K.mul a y) 3)) (LibRing.pw K (x) 6)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.mul u x) 3)) (LibRing.pw K (K.mul b s) 3)) (LibRing.pw K (x) 6)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 5))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-2)) (LibRing.pw K (K.mul u x) 3)) (LibRing.pw K (K.mul b s) 2)) (LibRing.pw K (x) 4)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 5)) (s))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (K.mul a y) 3)) (LibRing.pw K (x) 9)) (LibRing.pw K (m) 3)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (K.mul b s) 3)) (LibRing.pw K (x) 9)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.mul b s) 2)) (LibRing.pw K (x) 7)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 3)) (s))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 3)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 4)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.mul u x) 3)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 4)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.mul v m) 3)) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 4)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.mul v m) 2)) (LibRing.pw K (x) 3)) (m)) (LibRing.pw K (y) 4)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.mul u x) 3)) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.mul v m) 3)) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (s) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.mul v m) 2)) (LibRing.pw K (x) 3)) (m)) (LibRing.pw K (y) 3)) (LibRing.pw K (s) 3)) := by
  unfold vY
  lib_ring

set_option maxHeartbeats 0 in
theorem num (x y : R) : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.one) 3)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 5)) (LibRing.pw K (K.add y (K.mul x x)) 3)) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 3)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.one) 3)) (LibRing.pw K (K.one) 3)) (LibRing.pw K (x) 6)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.one) 3)) (LibRing.pw K (K.one) 3)) (LibRing.pw K (x) 6)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 5))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-2)) (LibRing.pw K (K.one) 3)) (LibRing.pw K (K.one) 2)) (LibRing.pw K (x) 4)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 5)) (K.add y (K.mul x x)))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (K.one) 3)) (LibRing.pw K (x) 9)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (K.one) 3)) (LibRing.pw K (x) 9)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.one) 2)) (LibRing.pw K (x) 7)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3)) (K.add y (K.mul x x)))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 3)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 4)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.one) 3)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 4)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.one) 3)) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 4)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (K.one) 2)) (LibRing.pw K (x) 3)) (LibRing.sub K x K.one)) (LibRing.pw K (y) 4)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.one) 3)) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.one) 3)) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3))) (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (K.one) 2)) (LibRing.pw K (x) 3)) (LibRing.sub K x K.one)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3)) = K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (y) 5)) (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (y) 6))) (K.mul (K.mul (LibRing.castZ K 3) (x)) (LibRing.pw K (y) 5))) (K.mul (K.mul (LibRing.castZ K 3) (x)) (LibRing.pw K (y) 6))) (K.mul (K.mul (LibRing.castZ K (-2)) (LibRing.pw K (x) 2)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K (-6)) (LibRing.pw K (x) 2)) (LibRing.pw K (y) 5))) (K.mul (K.mul (LibRing.castZ K (-3)) (LibRing.pw K (x) 2)) (LibRing.pw K (y) 6))) (K.mul (K.mul (LibRing.castZ K 5) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K 11) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 5))) (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 6))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 4)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K (-5)) (LibRing.pw K (x) 4)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K (-10)) (LibRing.pw K (x) 4)) (LibRing.pw K (y) 5))) (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (x) 5)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K 5) (LibRing.pw K (x) 5)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K 6) (LibRing.pw K (x) 5)) (LibRing.pw K (y) 5))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 6)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K (-5)) (LibRing.pw K (x) 6)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 6)) (LibRing.pw K (y) 5))) (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 7)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K 10) (LibRing.pw K (x) 7)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K (-5)) (LibRing.pw K (x) 8)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K (-3)) (LibRing.pw K (x) 8)) (LibRing.pw K (y) 4))) (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 9)) (LibRing.pw K (y) 2))) (K.mul (K.mul (LibRing.castZ K 11) (LibRing.pw K (x) 9)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K (-5)) (LibRing.pw K (x) 10)) (LibRing.pw K (y) 2))) (K.mul (K.mul (LibRing.castZ K (-3)) (LibRing.pw K (x) 10)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (x) 11)) (y))) (K.mul (K.mul (LibRing.castZ K 6) (LibRing.pw K (x) 11)) (LibRing.pw K (y) 2))) (K.mul (K.mul (LibRing.castZ K (-5)) (LibRing.pw K (x) 12)) (y))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 12)) (LibRing.pw K (y) 2))) (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 13))) (K.mul (K.mul (LibRing.castZ K 3) (LibRing.pw K (x) 13)) (y))) (K.mul (LibRing.castZ K (-2)) (LibRing.pw K (x) 14))) (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 15))) (LibRing.sub K (K.add (K.mul y y) y) (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))) := by
  lib_ring

theorem dw (x y u v a b m s : R) :
    K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 3) (LibRing.pw K (m) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (s) 3)) (K.mul (K.mul (K.mul (LibRing.pw K u 3) (LibRing.pw K v 3)) (LibRing.pw K a 3)) (LibRing.pw K b 3))
      = K.mul (K.mul (K.mul (LibRing.pw K (K.mul u x) 3) (LibRing.pw K (K.mul v m) 3)) (LibRing.pw K (K.mul a y) 3)) (LibRing.pw K (K.mul b s) 3) := by
  lib_ring

theorem zero_mul_r (x q : R) : K.mul q (LibRing.sub K (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2)) (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))) = K.zero := by
  lib_ring

/-- **Vélu's Y(τP) = Y(P).** -/
theorem inv_tau (x y u v a b : R)
    (hE : K.add (K.mul y y) y = LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))
    (hu : K.mul u x = K.one) (hv : K.mul v (LibRing.sub K x K.one) = K.one) (ha : K.mul a y = K.one)
    (hb : K.mul b (K.add y (K.mul x x)) = K.one) :
    vY K (LibRing.sub K (K.mul (K.mul y y) (LibRing.pw K u 3)) K.one) (K.neg (K.mul (K.mul x x) a)) (K.neg (K.mul (K.mul x x) b)) = vY K y u v := by
  apply VeluInv.of_sub K
  have hD : K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 3) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3)) (LibRing.sub K (vY K (LibRing.sub K (K.mul (K.mul y y) (LibRing.pw K u 3)) K.one) (K.neg (K.mul (K.mul x x) a)) (K.neg (K.mul (K.mul x x) b))) (vY K y u v)) = K.zero := by
    rw [clear K x y u v a b (LibRing.sub K x K.one) (K.add y (K.mul x x)), hu, hv, ha, hb, num K x y, hE]
    exact zero_mul_r K x _
  have hW : K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 3) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3)) (K.mul (K.mul (K.mul (LibRing.pw K u 3) (LibRing.pw K v 3)) (LibRing.pw K a 3)) (LibRing.pw K b 3)) = K.one := by
    rw [dw K x y u v a b (LibRing.sub K x K.one) (K.add y (K.mul x x)), hu, hv, ha, hb]
    lib_ring
  generalize (K.mul (K.mul (K.mul (LibRing.pw K (x) 3) (LibRing.pw K (LibRing.sub K x K.one) 3)) (LibRing.pw K (y) 3)) (LibRing.pw K (K.add y (K.mul x x)) 3)) = DD at hD hW ⊢
  generalize (LibRing.sub K (vY K (LibRing.sub K (K.mul (K.mul y y) (LibRing.pw K u 3)) K.one) (K.neg (K.mul (K.mul x x) a)) (K.neg (K.mul (K.mul x x) b))) (vY K y u v)) = Dl at hD ⊢
  generalize (K.mul (K.mul (K.mul (LibRing.pw K u 3) (LibRing.pw K v 3)) (LibRing.pw K a 3)) (LibRing.pw K b 3)) = WW at hW ⊢
  calc Dl = K.mul Dl (K.mul DD WW) := by rw [hW]; lib_ring
    _ = K.mul (K.mul DD Dl) WW := by lib_ring
    _ = K.mul K.zero WW := by rw [hD]
    _ = K.zero := by lib_ring

end VeluInvY

#print axioms VeluInvY.vY
#print axioms VeluInvY.clear
#print axioms VeluInvY.num
#print axioms VeluInvY.dw
#print axioms VeluInvY.zero_mul_r
#print axioms VeluInvY.inv_tau
