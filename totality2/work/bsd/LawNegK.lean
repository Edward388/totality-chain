/-
  bsd/LawNegK.lean — BSD goal T39F-E1c-1d, O branch: at a point P = (x1, y1) of the curve over K = ℚ[t]/(g) and
  Q = −P = (x1, −y1 − a1 x1 − a3), the chord addition law of LawTup9 has X3 = Z3 = 0 (bsd/LawNeg9: both are multiples
  of the curve equation of P), so its value is proportional to O = [0 : 1 : 0] (PropK, any Y3).
    neg_vals    X3(P, −P) = Z3(P, −P) = 0
    prop_O      [0, Y, 0] and [0, 1, 0] are proportional in any commutative ring
    aff_O       x2 = x1 and y1 + y2 + a1 x2 + a3 = 0  ⇒  PropK [X3, Y3, Z3] O
  Lean 4 core plus bsd/LawNeg9, bsd/PropK9. Proofs by hand.
-/
import bsd.LawNeg9
import bsd.PropK9

namespace LawNegK
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr LawTup9 PropK9

/-- [0, Y, 0] and [0, 1, 0] are proportional. -/
theorem prop_O {R : Type} (K : CRing R) (Y : R) : ∀ i j,
    K.mul (pick3 K.zero K.zero Y K.zero i) (pick3 K.zero K.zero K.one K.zero j)
      = K.mul (pick3 K.zero K.zero Y K.zero j) (pick3 K.zero K.zero K.one K.zero i) := by
  have hv : ∀ i, pick3 K.zero K.zero Y K.zero i = K.mul Y (pick3 K.zero K.zero K.one K.zero i) := fun i =>
    match i with
    | 0 => by show K.zero = K.mul Y K.zero; lib_ring
    | 1 => by show Y = K.mul Y K.one; lib_ring
    | 2 => by show K.zero = K.mul Y K.zero; lib_ring
    | _ + 3 => by show K.zero = K.mul Y K.zero; lib_ring
  intro i j
  rw [hv i, hv j]
  generalize pick3 K.zero K.zero K.one K.zero i = u
  generalize pick3 K.zero K.zero K.one K.zero j = v
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **X3 and Z3 vanish at (P, −P).** -/
theorem neg_vals (E : WCurve) (x1 y1 : Kt g)
    (h1 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y1) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x1) (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y1))) (CRing.neg KR (CRing.mul KR (x1) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x1)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR) :
    evalK g (tupX3 E) [x1.1, y1.1, kone g, x1.1, (CRing.add KR (CRing.add KR (CRing.neg KR y1) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x1))) (CRing.neg KR (kofIntK g n hg hg1 (aρ E 2)))).1, kone g] = []
    ∧ evalK g (tupZ3 E) [x1.1, y1.1, kone g, x1.1, (CRing.add KR (CRing.add KR (CRing.neg KR y1) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x1))) (CRing.neg KR (kofIntK g n hg hg1 (aρ E 2)))).1, kone g] = [] := by
  have hx := LawNeg9.neg_x (K := KR) (x1 := x1) (y1 := y1) (a1 := kofIntK g n hg hg1 (aρ E 0)) (a2 := kofIntK g n hg hg1 (aρ E 1)) (a3 := kofIntK g n hg hg1 (aρ E 2)) (a4 := kofIntK g n hg hg1 (aρ E 3)) (a6 := kofIntK g n hg hg1 (aρ E 4))
  have hz := LawNeg9.neg_z (K := KR) (x1 := x1) (y1 := y1) (a1 := kofIntK g n hg hg1 (aρ E 0)) (a2 := kofIntK g n hg hg1 (aρ E 1)) (a3 := kofIntK g n hg hg1 (aρ E 2)) (a4 := kofIntK g n hg hg1 (aρ E 3)) (a6 := kofIntK g n hg hg1 (aρ E 4))
  rw [h1, mul_zero] at hx hz
  refine ⟨(evalX3 g n hg hg1 E x1 y1 x1 _).trans ?_, (evalZ3 g n hg hg1 E x1 y1 x1 _).trans ?_⟩
  · exact congrArg Subtype.val hx
  · exact congrArg Subtype.val hz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The O branch of the affine sum.** -/
theorem aff_O (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y1) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x1) (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y1))) (CRing.neg KR (CRing.mul KR (x1) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x1)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR)
    (hx : x2 = x1)
    (hs : CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x2)) (kofIntK g n hg hg1 (aρ E 2)) = CRing.zero KR) :
    PropK g [evalK g (tupX3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g],
      evalK g (tupY3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g],
      evalK g (tupZ3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g]] (OK g) := by
  rw [hx] at hs ⊢
  have hy : y2 = CRing.add KR (CRing.add KR (CRing.neg KR y1) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x1))) (CRing.neg KR (kofIntK g n hg hg1 (aρ E 2))) := by
    have e : y2 = CRing.add KR (CRing.add KR (CRing.add KR (CRing.neg KR y1) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x1))) (CRing.neg KR (kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x1)) (kofIntK g n hg hg1 (aρ E 2))) := by
      generalize kofIntK g n hg hg1 (aρ E 0) = c1
      generalize kofIntK g n hg hg1 (aρ E 2) = c3
      lib_ring
    rw [hs] at e
    rw [e]
    lib_ring
  subst hy
  have v := neg_vals g n hg hg1 E x1 y1 h1
  rw [v.1, v.2, evalY3 g n hg hg1 E x1 y1 x1 _]
  exact propK_of g n hg hg1 (CRing.zero KR) _ (CRing.zero KR) (CRing.zero KR) (CRing.one KR) (CRing.zero KR) (prop_O KR _)

end
end LawNegK

#print axioms LawNegK.prop_O
#print axioms LawNegK.neg_vals
#print axioms LawNegK.aff_O
