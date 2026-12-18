/-
  bsd/Opp6.lean — BSD goal T39F-E1c-4 -3 (the affine, affine branch with opposite points): for P1 = [x : u : 1] and
  P2 = -P1 = [x : v : 1], v = -u - a1 x - a3, the second addition law L6 = bsd/LawTup6 takes the value
    L6(P1, -P1) = [0 : s^3 - 3 s F(x, u) : 0],   s = 2u + a1 x + a3,  F = Z3Aff6.wF,
  over any commutative ring. On the curve over K = Q[t]/(g) (NF g) this is [0 : s^3 : 0]: proportional to O, and
  nonzero when s is nonzero (P1 not of order 2).
    opp_x3_g, opp_y3_g, opp_z3_g   the identities over any commutative ring
    opp_vals                       the value over K on the curve
    nz_opp, prop_opp               the NzK and PropK clauses of MapsTo for L6 at (P1, -P1)
  Lean 4 core plus bsd/LawTup6/EX, EY, EZ, bsd/Z3Aff6, bsd/PropO. Proofs by hand.
-/
import bsd.LawTup6.EX
import bsd.LawTup6.EY
import bsd.Z3Aff6
import bsd.PropO

namespace Opp6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr Z3Aff6

/-- **The X entry of L6 at (P1, -P1) vanishes** (over any commutative ring). -/
theorem opp_x3_g {R : Type} (K : CRing R) (b0 b1 b2 b3 b4 x u : R) :
    (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castZ K (3)) (K.mul x b4)) (K.mul (castZ K (-1)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b2)))) (K.mul (castZ K (1)) (K.mul x (K.mul x b3)))) (K.mul (castZ K (-2)) (K.mul u (K.mul x b2)))) (K.mul (castZ K (-2)) (K.mul u (K.mul x (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)))))) (K.mul (castZ K (-1)) (K.mul u (K.mul x (K.mul x b0))))) (K.mul (castZ K (-1)) (K.mul u (K.mul u x)))) (K.mul (castZ K (-3)) (K.mul x b4))) (K.mul (castZ K (2)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b2)))) (K.mul (castZ K (1)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)))))) (K.mul (castZ K (1)) (K.mul x (K.mul x (K.mul x b1))))) (K.mul (castZ K (1)) (K.mul x (K.mul u b2)))) (K.mul (castZ K (2)) (K.mul x (K.mul u (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x b3)))) (K.mul (castZ K (1)) (K.mul x (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b0))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x (K.mul x b1))))) = K.zero := by
  lib_ring

/-- **The Y entry of L6 at (P1, -P1) is s^3 - 3 s F(x, u)** (over any commutative ring). -/
theorem opp_y3_g {R : Type} (K : CRing R) (b0 b1 b2 b3 b4 x u : R) :
    (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castZ K (-3)) (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b4)) (K.mul (castZ K (-1)) (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) (K.mul b2 b2)))) (K.mul (castZ K (1)) (K.mul x (K.mul b2 b3)))) (K.mul (castZ K (-3)) (K.mul x (K.mul b0 b4)))) (K.mul (castZ K (-1)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b3)))) (K.mul (castZ K (1)) (K.mul x (K.mul x (K.mul b1 b2))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x (K.mul b0 b3))))) (K.mul (castZ K (3)) (K.mul u b4))) (K.mul (castZ K (1)) (K.mul u (K.mul b2 b2)))) (K.mul (castZ K (1)) (K.mul u (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)))))) (K.mul (castZ K (2)) (K.mul u (K.mul x b3)))) (K.mul (castZ K (2)) (K.mul u (K.mul x (K.mul b0 b2))))) (K.mul (castZ K (2)) (K.mul u (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b0))))) (K.mul (castZ K (1)) (K.mul u (K.mul x (K.mul x b1))))) (K.mul (castZ K (1)) (K.mul u (K.mul x (K.mul x (K.mul b0 b0)))))) (K.mul (castZ K (-1)) (K.mul u (K.mul u (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)))))) (K.mul (castZ K (-1)) (K.mul x (K.mul b2 b3)))) (K.mul (castZ K (3)) (K.mul x (K.mul b0 b4)))) (K.mul (castZ K (-2)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b3)))) (K.mul (castZ K (-2)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) (K.mul b0 b2))))) (K.mul (castZ K (-2)) (K.mul x (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b1))))) (K.mul (castZ K (3)) (K.mul x (K.mul x (K.mul x b2))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x (K.mul x (K.mul b0 b1)))))) (K.mul (castZ K (1)) (K.mul x (K.mul u b3)))) (K.mul (castZ K (-2)) (K.mul x (K.mul u (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b0))))) (K.mul (castZ K (2)) (K.mul x (K.mul u (K.mul x b1))))) (K.mul (castZ K (3)) (K.mul x (K.mul u (K.mul x x))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x (K.mul b1 b2))))) (K.mul (castZ K (1)) (K.mul x (K.mul x (K.mul b0 b3))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b1))))) (K.mul (castZ K (-1)) (K.mul x (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) (K.mul b0 b0)))))) (K.mul (castZ K (-3)) (K.mul x (K.mul x (K.mul x b2))))) (K.mul (castZ K (1)) (K.mul x (K.mul x (K.mul x (K.mul b0 b1)))))) (K.mul (castZ K (-3)) (K.mul x (K.mul x (K.mul x (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)))))))
      = K.add (K.mul (K.add (K.add (K.add u u) (K.mul b0 x)) b2) (K.mul (K.add (K.add (K.add u u) (K.mul b0 x)) b2) (K.add (K.add (K.add u u) (K.mul b0 x)) b2))) (K.neg (K.mul (castZ K 3) (K.mul (K.add (K.add (K.add u u) (K.mul b0 x)) b2) (wF K b0 b1 b2 b3 b4 x u)))) := by
  unfold wF
  lib_ring

/-- **The Z entry of L6 at (P1, -P1) vanishes** (over any commutative ring). -/
theorem opp_z3_g {R : Type} (K : CRing R) (b0 b1 b2 b3 _b4 x u : R) :
    (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (castZ K (1)) (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b2)) (K.mul (castZ K (1)) (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2))))) (K.mul (castZ K (-1)) (K.mul x b3))) (K.mul (castZ K (1)) (K.mul x (K.mul (K.add (K.add (K.neg u) (K.neg (K.mul b0 x))) (K.neg b2)) b0)))) (K.mul (castZ K (-1)) (K.mul x (K.mul x b1)))) (K.mul (castZ K (-1)) (K.mul u b2))) (K.mul (castZ K (-1)) (K.mul u u))) (K.mul (castZ K (1)) (K.mul x b3))) (K.mul (castZ K (-3)) (K.mul x (K.mul x x)))) (K.mul (castZ K (-1)) (K.mul x (K.mul u b0)))) (K.mul (castZ K (1)) (K.mul x (K.mul x b1)))) (K.mul (castZ K (3)) (K.mul x (K.mul x x)))) = K.zero := by
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **On the curve, L6(P1, -P1) = [0 : s^3 : 0].** -/
theorem opp_vals (E : WCurve) (x u : Kt g) (hc : evalK g (eqE E) [x.1, u.1, kone g] = []) :
    valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x, u, CRing.one KR, x, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))), CRing.one KR].map Subtype.val) = [[], (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))).1, []] := by
  show [evalK g (LawTup6.tupX3 E) [x.1, u.1, kone g, x.1, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))).1, kone g],
    evalK g (LawTup6.tupY3 E) [x.1, u.1, kone g, x.1, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))).1, kone g],
    evalK g (LawTup6.tupZ3 E) [x.1, u.1, kone g, x.1, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))).1, kone g]] = _
  rw [LawTup6.evalX3 g n hg hg1 E x u x _, LawTup6.evalY3 g n hg hg1 E x u x _, LawTup6.evalZ3 g n hg hg1 E x u x _]
  try rw [show LawTup6.aρ E 0 = E.a1 from rfl]
  try rw [show LawTup6.aρ E 1 = E.a2 from rfl]
  try rw [show LawTup6.aρ E 2 = E.a3 from rfl]
  try rw [show LawTup6.aρ E 3 = E.a4 from rfl]
  try rw [show LawTup6.aρ E 4 = E.a6 from rfl]
  rw [opp_x3_g KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3) (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x u, opp_y3_g KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3) (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x u, opp_z3_g KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3) (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x u, on_curve g n hg hg1 E x u hc]
  have hy : CRing.add KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))) (CRing.neg KR (CRing.mul KR (castZ KR 3) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.zero KR)))) = (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))) := by
    lib_ring
  rw [hy]
  rfl

/-- **L6 does not vanish at (P1, -P1) on the curve when s is nonzero.** -/
theorem nz_opp (hnf : NF g) (E : WCurve) (x u : Kt g) (hc : evalK g (eqE E) [x.1, u.1, kone g] = [])
    (hs : (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)).1 ≠ []) :
    NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x, u, CRing.one KR, x, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))), CRing.one KR].map Subtype.val)) := by
  rw [opp_vals g n hg hg1 E x u hc]
  refine ⟨(CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)) (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))).1, List.Mem.tail _ (List.Mem.head _), ?_⟩
  intro h
  exact hs (CubeZero.cube_zero g n hg hg1 hnf _ (Subtype.ext h))

/-- **L6(P1, -P1) is proportional to O on the curve.** -/
theorem prop_opp (E : WCurve) (x u : Kt g) (hc : evalK g (eqE E) [x.1, u.1, kone g] = []) :
    PropK g (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x, u, CRing.one KR, x, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))), CRing.one KR].map Subtype.val)) (OK g) := by
  rw [opp_vals g n hg hg1 E x u hc]
  exact PropO.prop_O g n hg hg1 _

end

end Opp6

#print axioms Opp6.opp_x3_g
#print axioms Opp6.opp_y3_g
#print axioms Opp6.opp_z3_g
#print axioms Opp6.opp_vals
#print axioms Opp6.nz_opp
#print axioms Opp6.prop_opp
