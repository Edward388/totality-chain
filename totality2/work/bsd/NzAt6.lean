/-
  bsd/NzAt6.lean — BSD goal T39F-E1c-4 -3 (one point at O): over K = Q[t]/(g) with 1 ≠ 0, the second addition law
  L6 = bsd/LawTup6 does not vanish at (O, P2) or at (P1, O) for affine P1, P2: its Z entry there is −1, resp. 1
  (bsd/LawAt6O.Z3_OP, bsd/Law6AtO2.Z3_PO), so valAt of L6 has a nonzero entry (the NzK clause of MapsTo).
    neg_one_nz          −1 ≠ 0 in K when 1 ≠ 0
    z3_O_aff, z3_aff_O  the Z entry is −1, resp. 1
    nz_O_aff, nz_aff_O  the statements
  Lean 4 core plus bsd/LawAt6O, bsd/Law6AtO2. Proofs by hand.
-/
import bsd.LawAt6O
import bsd.Law6AtO2

namespace NzAt6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem neg_one_nz (hone : kone g ≠ []) : (CRing.neg KR (CRing.one KR)).1 ≠ [] := by
  intro h
  apply hone
  have e : CRing.neg KR (CRing.one KR) = CRing.zero KR := Subtype.ext h
  have e2 : CRing.one KR = CRing.zero KR :=
    calc CRing.one KR = CRing.neg KR (CRing.neg KR (CRing.one KR)) := by lib_ring
      _ = CRing.neg KR (CRing.zero KR) := by rw [e]
      _ = CRing.zero KR := by lib_ring
  exact congrArg Subtype.val e2

theorem z3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupZ3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.neg KR (CRing.one KR) := by
  rw [LawAt6O.Z3_OP, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (-1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) (CRing.one KR) = CRing.neg KR (CRing.one KR)
  lib_ring

theorem z3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupZ3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.one KR := by
  rw [Law6AtO2.Z3_PO, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) (CRing.one KR) = CRing.one KR
  lib_ring

/-- **L6 does not vanish at (O, P2), P2 affine.** -/
theorem nz_O_aff (hone : kone g ≠ []) (E : WCurve) (x2 y2 : Kt g) :
    NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  refine ⟨evalK g (LawTup6.tupZ3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
  rw [← eval_val g n hg hg1, z3_O_aff g n hg hg1 E x2 y2]
  exact neg_one_nz g n hg hg1 hone

/-- **L6 does not vanish at (P1, O), P1 affine.** -/
theorem nz_aff_O (hone : kone g ≠ []) (E : WCurve) (x1 y1 : Kt g) :
    NzK (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) := by
  refine ⟨evalK g (LawTup6.tupZ3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val),
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
  rw [← eval_val g n hg hg1, z3_aff_O g n hg hg1 E x1 y1]
  exact hone

end

end NzAt6

#print axioms NzAt6.neg_one_nz
#print axioms NzAt6.z3_O_aff
#print axioms NzAt6.z3_aff_O
#print axioms NzAt6.nz_O_aff
#print axioms NzAt6.nz_aff_O
