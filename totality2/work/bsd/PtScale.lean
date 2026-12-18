/-
  bsd/PtScale.lean — T39F-E1c (the witness is a point of E): if [x : y : 1] lies on E over K = Q[t]/(g) and d /= 0,
  then [d x : d y : d] is a point of E(K) in the sense of stmt/bsdf (PtE: three entries of K, one nonzero, eqE = 0),
  since eqE is homogeneous of degree 3 (bsd/AffPt.eval_scale_g). With bsd/ChordOnK this makes the value
  [x3 D : y3 D : D] of the second addition law at two points with different x a point of E(K).
    mul_one_k, zero_of_val     d 1 = d; an element with empty representative is 0
    pt_scaled                  the statement
    pt_O                       [0 : Y : 0] with Y /= 0 is a point of E(K) (the value at opposite points)
  Lean 4 core plus bsd/AffPt, bsd/ZeroZ. Proofs by hand.
-/
import bsd.AffPt
import bsd.ZeroZ

namespace PtScale
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval KInt LibRing

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem mul_one_k (d : Kt g) : CRing.mul KR d (CRing.one KR) = d := by lib_ring

/-- **[d x : d y : d] is a point of E(K).** -/
theorem pt_scaled (E : WCurve) (x y d : Kt g) (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hd : d.1 ≠ []) :
    PtE g E [(CRing.mul KR d x).1, (CRing.mul KR d y).1, (CRing.mul KR d (CRing.one KR)).1] := by
  have e := eval_val g n hg hg1 (eqE E) [CRing.mul KR d x, CRing.mul KR d y, CRing.mul KR d (CRing.one KR)]
  rw [AffPt.eval_scale_g KR (kofIntK g n hg hg1) E d x y] at e
  have e1 := eval_val g n hg hg1 (eqE E) [x, y, CRing.one KR]
  have hz : evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (eqE E)
      [x, y, CRing.one KR] = CRing.zero KR := Subtype.ext (e1.trans h)
  rw [hz] at e
  have z3 : CRing.mul KR d (CRing.mul KR d (CRing.mul KR d (CRing.zero KR))) = CRing.zero KR := by lib_ring
  rw [z3] at e
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · intro a ha
    cases ha with
    | head => exact (CRing.mul KR d x).2
    | tail _ ha =>
      cases ha with
      | head => exact (CRing.mul KR d y).2
      | tail _ ha =>
        cases ha with
        | head => exact (CRing.mul KR d (CRing.one KR)).2
        | tail _ ha => exact nomatch ha
  · refine ⟨(CRing.mul KR d (CRing.one KR)).1, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
    rw [mul_one_k g n hg hg1 d]
    exact hd
  · intro e' he'
    cases he' with
    | head => exact e.symm
    | tail _ h' => exact nomatch h'

/-- **[0 : Y : 0] with Y /= 0 is a point of E(K).** -/
theorem pt_O (E : WCurve) (Y : Kt g) (hY : Y.1 ≠ []) :
    PtE g E [(CRing.zero KR).1, Y.1, (CRing.zero KR).1] := by
  have e := eval_val g n hg hg1 (eqE E) [CRing.zero KR, Y, CRing.zero KR]
  rw [ZeroZ.eval_z0_g KR (kofIntK g n hg hg1) E (CRing.zero KR) Y] at e
  have z : CRing.mul KR (kofIntK g n hg hg1 (-1)) (CRing.mul KR (CRing.zero KR) (CRing.mul KR (CRing.zero KR)
      (CRing.zero KR))) = CRing.zero KR := by lib_ring
  rw [z] at e
  refine ⟨⟨rfl, ?_, ⟨Y.1, List.Mem.tail _ (List.Mem.head _), hY⟩⟩, ?_⟩
  · intro a ha
    cases ha with
    | head => exact (CRing.zero KR).2
    | tail _ ha =>
      cases ha with
      | head => exact Y.2
      | tail _ ha =>
        cases ha with
        | head => exact (CRing.zero KR).2
        | tail _ ha => exact nomatch ha
  · intro e' he'
    cases he' with
    | head => exact e.symm
    | tail _ h' => exact nomatch h'

end

end PtScale

#print axioms PtScale.mul_one_k
#print axioms PtScale.pt_scaled
#print axioms PtScale.pt_O
