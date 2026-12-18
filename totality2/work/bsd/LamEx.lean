/-
  bsd/LamEx.lean — BSD goal T39F-E1c-4 -3 (the slope of the second clause of stmt/bsdf/Sha.AffAddK): in
  K = Q[t]/(g) with g an NF every division by a nonzero element is possible (bsd/KInv.inv_ex), so the slope
  lam required by the second clause exists in both of its branches: the chord branch (x1 differs from x2,
  denominator x2 - x1) and the tangent branch (denominator 2 y1 + a1 x1 + a3).
    div_ex       a nonzero gives q with q * a = b                     (on Kt g)
    div_ex_raw   the same on canonical representatives
    sub_nz       x1 differs from x2 gives x2 - x1 nonzero
    lam_chord    the slope of the chord branch exists
    lam_tan      the slope of the tangent branch exists
  Lean 4 core plus bsd/KInv. Proofs by hand.
-/
import bsd.KInv

namespace LamEx
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KInv LibRing

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **Division by a nonzero element of K.** -/
theorem div_ex (hnf : NF g) (a b : Kt g) (ha : a.1 ≠ []) :
    ∃ q : Kt g, CRing.mul KR q a = b := by
  obtain ⟨c, hc⟩ := inv_ex g n hg hg1 hnf a ha
  refine ⟨CRing.mul KR b c, ?_⟩
  calc CRing.mul KR (CRing.mul KR b c) a = CRing.mul KR b (CRing.mul KR c a) := by lib_ring
    _ = CRing.mul KR b (CRing.one KR) := by rw [hc]
    _ = b := by lib_ring

include hg hg1 in
/-- **Division by a nonzero element, on canonical representatives.** -/
theorem div_ex_raw (hnf : NF g) (a b : QP) (hae : KElt g a) (hbe : KElt g b) (ha : a ≠ []) :
    ∃ q : QP, KElt g q ∧ kmul g q a = b := by
  obtain ⟨q, hq⟩ := div_ex g n hg hg1 hnf ⟨a, hae⟩ ⟨b, hbe⟩ ha
  exact ⟨q.1, q.2, congrArg Subtype.val hq⟩

/-- **A difference of distinct canonical elements is nonzero.** -/
theorem sub_nz (x1 x2 : Kt g) (hx : x1.1 ≠ x2.1) :
    (CRing.add KR x2 (CRing.neg KR x1)).1 ≠ [] := by
  intro h
  refine hx ?_
  have hz : CRing.add KR x2 (CRing.neg KR x1) = CRing.zero KR := Subtype.ext h
  have e : x2 = x1 :=
    calc x2 = CRing.add KR (CRing.add KR x2 (CRing.neg KR x1)) x1 := by lib_ring
      _ = CRing.add KR (CRing.zero KR) x1 := by rw [hz]
      _ = x1 := by lib_ring
  exact (congrArg Subtype.val e).symm

include hg hg1 in
/-- **The slope of the chord branch exists.** -/
theorem lam_chord (hnf : NF g) (x1 y1 x2 y2 : Kt g) (hx : x1.1 ≠ x2.1) :
    ∃ lam : QP, KElt g lam ∧
      kmul g lam (kadd g x2.1 (kneg g x1.1)) = kadd g y2.1 (kneg g y1.1) :=
  div_ex_raw g n hg hg1 hnf (kadd g x2.1 (kneg g x1.1)) (kadd g y2.1 (kneg g y1.1))
    (kadd_K g n hg hg1 x2.1 (kneg g x1.1)) (kadd_K g n hg hg1 y2.1 (kneg g y1.1))
    (sub_nz g n hg hg1 x1 x2 hx)

include hg hg1 in
/-- **The slope of the tangent branch exists.** -/
theorem lam_tan (hnf : NF g) (E : WCurve) (x1 y1 : Kt g)
    (hs : kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3) ≠ []) :
    ∃ lam : QP, KElt g lam ∧
      kmul g lam (kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3)) =
        kadd g (kadd g (kadd g (kmul g (kofInt g 3) (kmul g x1.1 x1.1))
          (kmul g (kofInt g (2 * E.a2)) x1.1)) (kofInt g E.a4)) (kneg g (kmul g (kofInt g E.a1) y1.1)) :=
  div_ex_raw g n hg hg1 hnf
    (kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3))
    (kadd g (kadd g (kadd g (kmul g (kofInt g 3) (kmul g x1.1 x1.1))
      (kmul g (kofInt g (2 * E.a2)) x1.1)) (kofInt g E.a4)) (kneg g (kmul g (kofInt g E.a1) y1.1)))
    (kadd_K g n hg hg1 _ _) (kadd_K g n hg hg1 _ _) hs

end

end LamEx

#print axioms LamEx.div_ex
#print axioms LamEx.div_ex_raw
#print axioms LamEx.sub_nz
#print axioms LamEx.lam_chord
#print axioms LamEx.lam_tan
