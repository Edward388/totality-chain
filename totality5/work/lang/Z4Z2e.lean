/-
  lang/Z4Z2e — T43, cycle 424: FullTwo's translation by T_a = (−a², 0) in the chord form through T_a.

  For y² = x(x + a²)(x + b²) (FullTwo with roots −a², −b²), σ_a = FullTwo.ta (−a²) (−b²). For x ≠ −a² on the curve,
    sa_gen    σ_a(x, y) = (sxlE x μ, sxlyE x μ),  μ = y/(x + a²),  sxlE = μ² − (a² + b²) − x + a²,  sxlyE = −μ(sxlE + a²)
  (the same formulas as lang/Z4Z2b's sxl/sxly). Certificate: 6 terms. Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.FullTwo

namespace Z4Z2e

open FTAChain ZMod YMChain ConicSum G4Gen G4Map G5Two

variable (m : Nat) (a b : Zp (2 * m + 1 + 1))

theorem sub0' (p q : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).add p ((ring (2 * m + 1 + 1)).neg q) = (ring (2 * m + 1 + 1)).zero) : p = q := by
  calc p = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add p ((ring (2 * m + 1 + 1)).neg q)) q := by lib_ring
    _ = q := by rw [h]; lib_ring

def sxlE (a b x k : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (k) (k)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))))) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).mul (a) (a))
def sxlyE (a b x k : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (k) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (k) (k)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))))) ((ring (2 * m + 1 + 1)).neg (x))) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).mul (a) (a)))))
def sa : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :=
  FullTwo.ta m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))

theorem sa_gen (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x)) (hx : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))) ≠ (ring (2 * m + 1 + 1)).zero) :
    sa m a b (some (x, y)) = some (sxlE m a b x ((ring (2 * m + 1 + 1)).mul y (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))))), sxlyE m a b x ((ring (2 * m + 1 + 1)).mul y (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))))) := by
  unfold sa FullTwo.ta
  rw [FullTwo.TT_gen m _ _ _ _ _ (FullTwo.hpa m _ _) x y (by unfold G5Two.c2; rw [hc]; lib_ring) hx]
  unfold t2x t2y
  have hw := iv_mul_self m hpr _ hx
  generalize iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))))) = w at hw ⊢
  have hx1 : sxlE m a b x ((ring (2 * m + 1 + 1)).mul y w) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))) w) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) := by
    apply sub0' m
    unfold sxlE
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul w (w)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).mul (b) (b))) x))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a (a)))) ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul w (x)))) ((ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).mul x (x)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul w ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a)))))) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hc, hw]; lib_ring
  apply congrArg some; apply Prod.ext
  · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))) w) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) = sxlE m a b x ((ring (2 * m + 1 + 1)).mul y w)
    exact hx1.symm
  · show (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) (b)))))) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul w w))) = _
    show _ = sxlyE m a b x ((ring (2 * m + 1 + 1)).mul y w)
    rw [show sxlyE m a b x ((ring (2 * m + 1 + 1)).mul y w) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul y w) ((ring (2 * m + 1 + 1)).add (sxlE m a b x ((ring (2 * m + 1 + 1)).mul y w)) ((ring (2 * m + 1 + 1)).mul (a) (a))))) from rfl, hx1]
    lib_ring

end Z4Z2e

#print axioms Z4Z2e.sa_gen
