/-
  lang/VeluInv — G4 (b2), E2-a1: **Vélu's X is invariant under the translation τ = (· + T)** on 11a3 : y² + y = x³ − x²,
  T = (0, 0), directly (no orbit): with u x = 1, v (x − 1) = 1 and the translate τP = (−y u², ·), whose inverse atoms are
  −x² a (a y = 1) and −x² b (b (y + x²) = 1),
    X(−y u², −x² a, −x² b) = X(x, u, v)        X(x, u, v) = x + u² + 2v + v²  (lang/VeluOrb.vX)
  Certificate: D Δ = G(u x, v (x − 1), a y, b (y + x²)) with D = x²(x − 1)²y²(y + x²)² (all factors kept as atoms), the
  cleared numerator is q · (y² + y − x³ + x²) (10 terms), and D · u²v²a²b² = 1.
    clear        D Δ = G (atoms m = x − 1, s = y + x²)
    num          G(1, 1, 1, 1) = q · c
    dw           D W = (u x)²(v (x − 1))²(a y)²(b (y + x²))²
    of_sub       Δ = 0 ⇒ equality
    inv_tau      the invariance
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.VeluOrb

namespace VeluInv

variable {R : Type} (K : DetChain.CRing R)

theorem clear (x y u v a b m s : R) :
    K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2)) (LibRing.sub K (VeluOrb.vX K (K.neg (K.mul (y) (K.mul (u) (u)))) (K.neg (K.mul (K.mul (x) (x)) (a))) (K.neg (K.mul (K.mul (x) (x)) (b)))) (VeluOrb.vX K x u v))
      = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (y) (LibRing.pw K (K.mul u x) 2)) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2))) (K.mul (K.mul (K.mul (LibRing.pw K (x) 6) (LibRing.pw K (K.mul a y) 2)) (LibRing.pw K (m) 2)) (LibRing.pw K (s) 2))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (x) 4)) (K.mul b s)) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2)) (s)))) (K.mul (K.mul (K.mul (LibRing.pw K (x) 6) (LibRing.pw K (K.mul b s) 2)) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2))) (K.neg (K.mul (K.mul (K.mul (K.mul (x) (LibRing.pw K (x) 2)) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2)))) (K.neg (K.mul (K.mul (K.mul (LibRing.pw K (K.mul u x) 2) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2)))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (x) 2)) (K.mul v m)) (m)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2)))) (K.neg (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (K.mul v m) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2))) := by
  unfold VeluOrb.vX
  lib_ring

theorem num (x y : R) : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (y) (LibRing.pw K (K.one) 2)) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2))) (K.mul (K.mul (K.mul (LibRing.pw K (x) 6) (LibRing.pw K (K.one) 2)) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (x) 4)) (K.one)) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (K.add y (K.mul x x))))) (K.mul (K.mul (K.mul (LibRing.pw K (x) 6) (LibRing.pw K (K.one) 2)) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2))) (K.neg (K.mul (K.mul (K.mul (K.mul (x) (LibRing.pw K (x) 2)) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2)))) (K.neg (K.mul (K.mul (K.mul (LibRing.pw K (K.one) 2) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2)))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (LibRing.castZ K 2) (LibRing.pw K (x) 2)) (K.one)) (LibRing.sub K x K.one)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2)))) (K.neg (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2))) = K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (y) 3)) (K.mul (K.mul (LibRing.castZ K 2) (x)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 2)) (LibRing.pw K (y) 2))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 2)) (LibRing.pw K (y) 3))) (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 3)) (LibRing.pw K (y) 2))) (K.mul (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 5)) (LibRing.pw K (y) 2))) (K.mul (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 6)) (y))) (K.mul (K.mul (LibRing.castZ K (-2)) (LibRing.pw K (x) 7)) (y))) (K.mul (LibRing.castZ K 1) (LibRing.pw K (x) 8))) (K.mul (LibRing.castZ K (-1)) (LibRing.pw K (x) 9))) (LibRing.sub K (K.add (K.mul y y) y) (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))) := by
  lib_ring

theorem dw (x y u v a b m s : R) :
    K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (m) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (s) 2)) (K.mul (K.mul (K.mul (K.mul u u) (K.mul v v)) (K.mul a a)) (K.mul b b))
      = K.mul (K.mul (K.mul (K.mul (K.mul u x) (K.mul u x)) (K.mul (K.mul v m) (K.mul v m))) (K.mul (K.mul a y) (K.mul a y))) (K.mul (K.mul b s) (K.mul b s)) := by
  lib_ring

theorem of_sub (L Rr : R) (h : LibRing.sub K L Rr = K.zero) : L = Rr := by
  calc L = K.add Rr (LibRing.sub K L Rr) := by lib_ring
    _ = K.add Rr K.zero := by rw [h]
    _ = Rr := by lib_ring

theorem zero_mul_r (x q : R) : K.mul q ((LibRing.sub K (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2)) (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2)))) = K.zero := by
  lib_ring

/-- **Vélu's X(τP) = X(P).** -/
theorem inv_tau (x y u v a b : R)
    (hE : K.add (K.mul y y) y = LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))
    (hu : K.mul u x = K.one) (hv : K.mul v (LibRing.sub K x K.one) = K.one) (ha : K.mul a y = K.one)
    (hb : K.mul b (K.add y (K.mul x x)) = K.one) :
    VeluOrb.vX K (K.neg (K.mul (y) (K.mul (u) (u)))) (K.neg (K.mul (K.mul (x) (x)) (a))) (K.neg (K.mul (K.mul (x) (x)) (b))) = VeluOrb.vX K x u v := by
  apply of_sub K
  have hD : K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2)) (LibRing.sub K (VeluOrb.vX K (K.neg (K.mul (y) (K.mul (u) (u)))) (K.neg (K.mul (K.mul (x) (x)) (a))) (K.neg (K.mul (K.mul (x) (x)) (b)))) (VeluOrb.vX K x u v)) = K.zero := by
    rw [clear K x y u v a b (LibRing.sub K x K.one) (K.add y (K.mul x x)), hu, hv, ha, hb, num K x y, hE]
    exact zero_mul_r K x _
  have hW : K.mul (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2)) (K.mul (K.mul (K.mul (K.mul u u) (K.mul v v)) (K.mul a a)) (K.mul b b)) = K.one := by
    rw [dw K x y u v a b (LibRing.sub K x K.one) (K.add y (K.mul x x)), hu, hv, ha, hb]
    lib_ring
  generalize (K.mul (K.mul (K.mul (LibRing.pw K (x) 2) (LibRing.pw K (LibRing.sub K x K.one) 2)) (LibRing.pw K (y) 2)) (LibRing.pw K (K.add y (K.mul x x)) 2)) = DD at hD hW ⊢
  generalize (LibRing.sub K (VeluOrb.vX K (K.neg (K.mul (y) (K.mul (u) (u)))) (K.neg (K.mul (K.mul (x) (x)) (a))) (K.neg (K.mul (K.mul (x) (x)) (b)))) (VeluOrb.vX K x u v)) = Dl at hD ⊢
  generalize (K.mul (K.mul (K.mul (K.mul u u) (K.mul v v)) (K.mul a a)) (K.mul b b)) = WW at hW ⊢
  calc Dl = K.mul Dl (K.mul DD WW) := by rw [hW]; lib_ring
    _ = K.mul (K.mul DD Dl) WW := by lib_ring
    _ = K.mul K.zero WW := by rw [hD]
    _ = K.zero := by lib_ring

end VeluInv

#print axioms VeluInv.clear
#print axioms VeluInv.num
#print axioms VeluInv.dw
#print axioms VeluInv.of_sub
#print axioms VeluInv.zero_mul_r
#print axioms VeluInv.inv_tau
