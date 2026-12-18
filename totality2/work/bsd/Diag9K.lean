/-
  bsd/Diag9K.lean — BSD goal T39F-E1c-4 -13 (the diagonal and opposite branches of L9 over Q[t]/(g)): the generic
  identities of bsd/Diag9 evaluated at points of kRing (bsd/LawTup9 evalX3, evalZ3):
    z3_diag_k   for a point P = [x : y : 1] of the curve, Z3(P, P) = 3 s^3 with s = 2y + a1 x + a3
    z3_opp_k    Z3(P, -P) = 0 with -P = [x : -y - a1 x - a3 : 1] (any x, y)
    x3_opp_k    X3(P, -P) = 0
  Lean 4 core plus bsd/Diag9, bsd/LawTup9/EX, bsd/LawTup9/EZ. Proofs by hand.
-/
import bsd.Diag9
import bsd.LawTup9.EX
import bsd.LawTup9.EZ

namespace Diag9K
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- -P = [x : -y - a1 x - a3 : 1]. -/
def yneg (E : WCurve) (x y : Kt g) : Kt g :=
  CRing.neg KR (CRing.add KR (CRing.add KR y (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3))

/-- s = 2y + a1 x + a3. -/
def sK (E : WCurve) (x y : Kt g) : Kt g :=
  CRing.add KR (CRing.add KR (CRing.add KR y y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **Doubling: on the curve the Z entry of L9 at (P, P) is 3 s^3.** -/
theorem z3_diag_k (E : WCurve) (x y : Kt g) (h : evalK g (eqE E) [x.1, y.1, kone g] = []) :
    evalK g (LawTup9.tupZ3 E) [x.1, y.1, kone g, x.1, y.1, kone g]
      = (CRing.mul KR (castZ KR 3) (CRing.mul KR (sK g n hg hg1 E x y)
          (CRing.mul KR (sK g n hg hg1 E x y) (sK g n hg hg1 E x y)))).1 := by
  rw [LawTup9.evalZ3 g n hg hg1 E x y x y]
  apply congrArg Subtype.val
  try rw [show LawTup9.aρ E 0 = E.a1 from rfl]
  try rw [show LawTup9.aρ E 1 = E.a2 from rfl]
  try rw [show LawTup9.aρ E 2 = E.a3 from rfl]
  try rw [show LawTup9.aρ E 3 = E.a4 from rfl]
  try rw [show LawTup9.aρ E 4 = E.a6 from rfl]
  rw [Diag9.z3_diag KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6), Z3Aff6.on_curve g n hg hg1 E x y h]
  unfold sK
  lib_ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The Z entry of L9 at (P, -P) is 0.** -/
theorem z3_opp_k (E : WCurve) (x y : Kt g) :
    evalK g (LawTup9.tupZ3 E) [x.1, y.1, kone g, x.1, (yneg g n hg hg1 E x y).1, kone g] = (CRing.zero KR).1 := by
  rw [LawTup9.evalZ3 g n hg hg1 E x y x (yneg g n hg hg1 E x y)]
  apply congrArg Subtype.val
  try rw [show LawTup9.aρ E 0 = E.a1 from rfl]
  try rw [show LawTup9.aρ E 1 = E.a2 from rfl]
  try rw [show LawTup9.aρ E 2 = E.a3 from rfl]
  try rw [show LawTup9.aρ E 3 = E.a4 from rfl]
  try rw [show LawTup9.aρ E 4 = E.a6 from rfl]
  unfold yneg
  rw [Diag9.z3_opp KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6)]
  generalize Z3Aff6.wF KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x y = w
  lib_ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The X entry of L9 at (P, -P) is 0.** -/
theorem x3_opp_k (E : WCurve) (x y : Kt g) :
    evalK g (LawTup9.tupX3 E) [x.1, y.1, kone g, x.1, (yneg g n hg hg1 E x y).1, kone g] = (CRing.zero KR).1 := by
  rw [LawTup9.evalX3 g n hg hg1 E x y x (yneg g n hg hg1 E x y)]
  apply congrArg Subtype.val
  try rw [show LawTup9.aρ E 0 = E.a1 from rfl]
  try rw [show LawTup9.aρ E 1 = E.a2 from rfl]
  try rw [show LawTup9.aρ E 2 = E.a3 from rfl]
  try rw [show LawTup9.aρ E 3 = E.a4 from rfl]
  try rw [show LawTup9.aρ E 4 = E.a6 from rfl]
  unfold yneg
  rw [Diag9.x3_opp KR x y (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6)]
  generalize Z3Aff6.wF KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3)
    (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x y = w
  lib_ring

end

end Diag9K

#print axioms Diag9K.yneg
#print axioms Diag9K.sK
#print axioms Diag9K.z3_diag_k
#print axioms Diag9K.z3_opp_k
#print axioms Diag9K.x3_opp_k
