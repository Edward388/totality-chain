/-
  bsd/Z3Aff6.lean — BSD goal T39F-E1c-4 -3 (the affine, affine branch with different x): for affine points
  P1 = [x1 : y1 : 1], P2 = [x2 : y2 : 1] of E(K), K = Q[t]/(g) with NF g, the Z entry of the second addition law
  L6 = bsd/LawTup6 is
    Z3 = (x2 - x1)^3 + F(x2, y2) - F(x1, y1),   F = the affine Weierstrass polynomial,
  so on the curve Z3 = (x2 - x1)^3, which is nonzero when x1 differs from x2 (K is a domain, bsd/CubeZero).
    wF          the affine Weierstrass polynomial y^2 + a1 x y + a3 y - x^3 - a2 x^2 - a4 x - a6
    z3_id_g     the identity over any commutative ring
    eval_aff_g  eqE at [x : y : 1] over any commutative ring
    on_curve    a point of the curve over K makes wF vanish
    z3_aff      the Z entry of L6 on the curve is (x2 - x1)^3
    nz_aff_aff  L6 does not vanish at (P1, P2) when x1 differs from x2
  Lean 4 core plus bsd/LawTup6/EZ, bsd/CubeZero, bsd/KInt. Proofs by hand.
-/
import bsd.LawTup6.EZ
import bsd.CubeZero
import bsd.KInt

namespace Z3Aff6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

/-- The affine Weierstrass polynomial with coefficients b0 = a1, b1 = a2, b2 = a3, b3 = a4, b4 = a6. -/
def wF {R : Type} (K : CRing R) (b0 b1 b2 b3 b4 x y : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add (K.mul y y) (K.mul b0 (K.mul x y))) (K.mul b2 y))
    (K.neg (K.mul x (K.mul x x)))) (K.neg (K.mul b1 (K.mul x x)))) (K.neg (K.mul b3 x))) (K.neg b4)

/-- **The Z entry of L6 at affine points is (x2 - x1)^3 + F(x2, y2) - F(x1, y1)** (over any commutative ring). -/
theorem z3_id_g {R : Type} (K : CRing R) (b0 b1 b2 b3 b4 x1 y1 x2 y2 : R) :
    (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castZ K (1)) (K.mul y2 b2)) (K.mul (castZ K (1)) (K.mul y2 y2))) (K.mul (castZ K (-1)) (K.mul x2 b3))) (K.mul (castZ K (1)) (K.mul x2 (K.mul y2 b0)))) (K.mul (castZ K (-1)) (K.mul x2 (K.mul x2 b1)))) (K.mul (castZ K (-1)) (K.mul y1 b2))) (K.mul (castZ K (-1)) (K.mul y1 y1))) (K.mul (castZ K (1)) (K.mul x1 b3))) (K.mul (castZ K (-3)) (K.mul x1 (K.mul x2 x2)))) (K.mul (castZ K (-1)) (K.mul x1 (K.mul y1 b0)))) (K.mul (castZ K (1)) (K.mul x1 (K.mul x1 b1)))) (K.mul (castZ K (3)) (K.mul x1 (K.mul x1 x2))))
      = K.add (K.add (K.mul (K.add x2 (K.neg x1)) (K.mul (K.add x2 (K.neg x1)) (K.add x2 (K.neg x1))))
          (wF K b0 b1 b2 b3 b4 x2 y2)) (K.neg (wF K b0 b1 b2 b3 b4 x1 y1)) := by
  unfold wF
  lib_ring

/-- **eqE at [x : y : 1]** (over any commutative ring). -/
theorem eval_aff_g {R : Type} (K : CRing R) (ofI : Int → R) (E : WCurve) (x y : R) :
    evalG K.add K.mul K.zero K.one ofI (eqE E) [x, y, K.one]
      = K.add (K.add (K.add (K.add (K.add (K.add (K.mul (ofI 1) (K.mul y y)) (K.mul (ofI E.a1) (K.mul x y)))
          (K.mul (ofI E.a3) y)) (K.mul (ofI (-1)) (K.mul x (K.mul x x)))) (K.mul (ofI (-E.a2)) (K.mul x x)))
          (K.mul (ofI (-E.a4)) x)) (ofI (-E.a6)) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (ofI (1)) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul (K.mul K.one K.one) K.one))))) (K.mul (ofI (E.a1)) (K.mul (K.mul K.one x) (K.mul (K.mul K.one y) (K.mul (K.mul K.one K.one) K.one))))) (K.mul (ofI (E.a3)) (K.mul K.one (K.mul (K.mul K.one y) (K.mul (K.mul (K.mul K.one K.one) K.one) K.one))))) (K.mul (ofI (-1)) (K.mul (K.mul (K.mul (K.mul K.one x) x) x) (K.mul K.one (K.mul K.one K.one))))) (K.mul (ofI (-E.a2)) (K.mul (K.mul (K.mul K.one x) x) (K.mul K.one (K.mul (K.mul K.one K.one) K.one))))) (K.mul (ofI (-E.a4)) (K.mul (K.mul K.one x) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) K.one))))) (K.mul (ofI (-E.a6)) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul (K.mul K.one K.one) K.one) K.one) K.one))))) = _
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **A point [x : y : 1] of the curve over K makes wF vanish.** -/
theorem on_curve (E : WCurve) (x y : Kt g) (h : evalK g (eqE E) [x.1, y.1, kone g] = []) :
    wF KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
      (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x y = CRing.zero KR := by
  have e := eval_val g n hg hg1 (eqE E) [x, y, CRing.one KR]
  rw [eval_aff_g] at e
  have e2 : _ = CRing.zero KR := Subtype.ext (e.trans h)
  rw [kofIntK_neg g n hg hg1 E.a2, kofIntK_neg g n hg hg1 E.a4, kofIntK_neg g n hg hg1 E.a6,
    kofIntK_neg g n hg hg1 1, kofIntK_one g n hg hg1] at e2
  rw [← e2]
  unfold wF
  lib_ring

/-- **On the curve the Z entry of L6 at (P1, P2) is (x2 - x1)^3.** -/
theorem z3_aff (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = []) :
    evalK g (LawTup6.tupZ3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g]
      = (CRing.mul KR (CRing.add KR x2 (CRing.neg KR x1))
          (CRing.mul KR (CRing.add KR x2 (CRing.neg KR x1)) (CRing.add KR x2 (CRing.neg KR x1)))).1 := by
  rw [LawTup6.evalZ3 g n hg hg1 E x1 y1 x2 y2]
  apply congrArg Subtype.val
  rw [show LawTup6.aρ E 0 = E.a1 from rfl, show LawTup6.aρ E 1 = E.a2 from rfl,
    show LawTup6.aρ E 2 = E.a3 from rfl, show LawTup6.aρ E 3 = E.a4 from rfl]
  rw [z3_id_g KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x1 y1 x2 y2,
    on_curve g n hg hg1 E x1 y1 h1, on_curve g n hg hg1 E x2 y2 h2]
  lib_ring

/-- **L6 does not vanish at (P1, P2) on the curve when x1 differs from x2.** -/
theorem nz_aff_aff (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hx : x1.1 ≠ x2.1) :
    NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  refine ⟨evalK g (LawTup6.tupZ3 E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
  intro h
  apply hx
  have hc := (z3_aff g n hg hg1 E x1 y1 x2 y2 h1 h2).symm.trans h
  have hd := CubeZero.cube_zero g n hg hg1 hnf (CRing.add KR x2 (CRing.neg KR x1)) (Subtype.ext hc)
  have hd' : CRing.add KR x2 (CRing.neg KR x1) = CRing.zero KR := Subtype.ext hd
  have e : x2 = x1 :=
    calc x2 = CRing.add KR (CRing.add KR x2 (CRing.neg KR x1)) x1 := by lib_ring
      _ = CRing.add KR (CRing.zero KR) x1 := by rw [hd']
      _ = x1 := by lib_ring
  exact (congrArg Subtype.val e).symm

end

end Z3Aff6

#print axioms Z3Aff6.wF
#print axioms Z3Aff6.z3_id_g
#print axioms Z3Aff6.eval_aff_g
#print axioms Z3Aff6.on_curve
#print axioms Z3Aff6.z3_aff
#print axioms Z3Aff6.nz_aff_aff
