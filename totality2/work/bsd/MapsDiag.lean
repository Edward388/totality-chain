/-
  bsd/MapsDiag.lean — BSD goal T39F-E1c-4 -13 (the tangent branch of the cover): for a number field K = Q[t]/(g)
  (NF g) and an affine point P = (x, y) of E over K with s = 2y + a1 x + a3 nonzero, the cover cov E = [L9, L6]
  (bsd/MapsAtO) sends the pair (P, P) to the value of L9:
    the six-term law vanishes on the diagonal (bsd/Diag6, bsd/Diag6Y), and the Z entry of L9 at (P, P) is 3 s^3
    (bsd/Diag9K.z3_diag_k), which is nonzero since K has no zero divisors (bsd/KDom.dom) and 3 is nonzero
    (bsd/ThreeNz.three_nz). Then bsd/MapsOne.maps_9.
    mul_nz        a b nonzero when a, b nonzero (NF g)
    three_nzK     3 nonzero in K
    six_zero      the six-term value at (P, P) is zero
    nine_nz       the nine-term value at (P, P) is nonzero
    maps_diag     the statement
  Lean 4 core plus bsd/Diag6, bsd/Diag6Y, bsd/Diag9K, bsd/MapsOne, bsd/ThreeNz, bsd/KDom. Proofs by hand.
-/
import bsd.Diag6
import bsd.Diag6Y
import bsd.Diag9K
import bsd.MapsOne
import bsd.ThreeNz
import bsd.KDom

namespace MapsDiag
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **A product of nonzero elements of Q[t]/(g) is nonzero (NF g).** -/
theorem mul_nz (hnf : NF g) (a b : Kt g) (ha : a.1 ≠ []) (hb : b.1 ≠ []) : (CRing.mul KR a b).1 ≠ [] := fun h => by
  cases KDom.dom g n hg hg1 hnf a b (Subtype.ext h) with
  | inl e => exact ha e
  | inr e => exact hb e

include hg hg1 in
/-- **3 is nonzero in Q[t]/(g).** -/
theorem three_nzK (hone : kone g ≠ []) : (castZ KR 3).1 ≠ [] := by
  rw [← kofIntK_castZ g n hg hg1 3]
  exact ThreeNz.three_nz g n hg hg1 hone

/-- The diagonal point list [x, y, 1, x, y, 1]. -/
def dxs (x y : Kt g) : List QP := [x.1, y.1, kone g, x.1, y.1, kone g]

include hg hg1 in
/-- **The six-term value at (P, P) is zero.** -/
theorem six_zero (E : WCurve) (x y : Kt g) :
    ¬ NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] (dxs g x y)) := by
  intro ⟨a, ha, hne⟩
  have hX := Diag6.x3_diag6 g n hg hg1 E x y
  have hY := Diag6.y3_diag6 g n hg hg1 E x y
  have hZ := Diag6.z3_diag6 g n hg hg1 E x y
  cases ha with
  | head _ => exact hne hX
  | tail _ h1 =>
    cases h1 with
    | head _ => exact hne hY
    | tail _ h2 =>
      cases h2 with
      | head _ => exact hne hZ
      | tail _ h3 => exact nomatch h3

/-- **The nine-term value at (P, P) is nonzero when s is nonzero.** -/
theorem nine_nz (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 ≠ []) :
    NzK (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] (dxs g x y)) := by
  refine ⟨evalK g (LawTup9.tupZ3 E) (dxs g x y), List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
  rw [show dxs g x y = [x.1, y.1, kone g, x.1, y.1, kone g] from rfl, Diag9K.z3_diag_k g n hg hg1 E x y h]
  exact mul_nz g n hg hg1 hnf _ _ (three_nzK g n hg hg1 hone)
    (mul_nz g n hg hg1 hnf _ _ hs (mul_nz g n hg hg1 hnf _ _ hs hs))

/-- **The cover sends (P, P) to the value of L9 (tangent branch, s nonzero).** -/
theorem maps_diag (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 ≠ []) :
    MapsTo g (MapsAtO.cov E) (dxs g x y)
      (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] (dxs g x y)) :=
  MapsOne.maps_9 g n hg hg1 E (dxs g x y) (six_zero g n hg hg1 E x y) (nine_nz g n hg hg1 hnf hone E x y h hs)

end

end MapsDiag

#print axioms MapsDiag.mul_nz
#print axioms MapsDiag.three_nzK
#print axioms MapsDiag.six_zero
#print axioms MapsDiag.nine_nz
#print axioms MapsDiag.maps_diag
