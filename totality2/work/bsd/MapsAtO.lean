/-
  bsd/MapsAtO.lean — BSD goal T39F-E1c-4 (the addition map at a point O, MapsTo): the cover cov E = [L9, L6]
  (bsd/LawTup9, bsd/LawTup6) sends (O, O) to O and (O, P2) to P2 for affine P2 = [x2 : y2 : 1] over
  K = Q[t]/(g) with 1 ≠ 0 (stmt/bsdf/Sha.MapsTo: the target is nonzero, some tuple of the cover does not vanish,
  and every nonvanishing tuple is proportional to the target).
    mem2                         membership in a two-element list
    x36_O_O, y36_O_O, z36_O_O    L6 at (O, O) is the zero vector
    prop6_O_O                    so it is proportional to O
    cov, maps_O_O, maps_O_aff    the statements (bsd/ThreeNz, bsd/NzAt6, bsd/PropAt9, bsd/PropAt6)
  Lean 4 core plus bsd/PropAt6, bsd/PropAt9. Proofs by hand.
-/
import bsd.PropAt6
import bsd.PropAt9

namespace MapsAtO
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

theorem mem2 {α : Type} (P : α → Prop) (a b : α) (ha : P a) (hb : P b) : ∀ x, x ∈ [a, b] → P x
  | _, .head _ => ha
  | _, .tail _ (.head _) => hb
  | _, .tail _ (.tail _ h) => nomatch h

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem x36_O_O (E : WCurve) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupX3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.zero KR) (CRing.zero KR) := by
  rw [LawAt6O.X3_OP]
  lib_ring

theorem y36_O_O (E : WCurve) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupY3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.one KR) (CRing.zero KR) := by
  rw [LawAt6O.Y3_OP]
  lib_ring

theorem z36_O_O (E : WCurve) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupZ3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.zero KR) (CRing.zero KR) := by
  rw [LawAt6O.Z3_OP]
  lib_ring

/-- L6 at (O, O) is the zero vector, proportional to O. -/
theorem prop6_O_O (E : WCurve) :
    PropK g (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] := by
  have h := PropScale.prop_scale_l g n hg hg1 (CRing.zero KR).1 [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] (PtCases.prop_refl g n hg hg1 [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1])
  have e : valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)
      = [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1].map (fun a => kmul g a (CRing.zero KR).1) := by
    show [evalK g (LawTup6.tupX3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup6.tupY3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup6.tupZ3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)]
      = [kmul g (CRing.zero KR).1 (CRing.zero KR).1, kmul g (CRing.one KR).1 (CRing.zero KR).1, kmul g (CRing.zero KR).1 (CRing.zero KR).1]
    rw [← eval_val g n hg hg1 (LawTup6.tupX3 E), ← eval_val g n hg hg1 (LawTup6.tupY3 E),
      ← eval_val g n hg hg1 (LawTup6.tupZ3 E), x36_O_O g n hg hg1 E, y36_O_O g n hg hg1 E, z36_O_O g n hg hg1 E]
    all_goals rfl
  rw [e]
  exact h

end

/-- The cover of the addition map: the first law L9 and the second law L6. -/
def cov (E : WCurve) : List (List IPoly) :=
  [[LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E], [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]]

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The cover sends (O, O) to O.** -/
theorem maps_O_O (hone : kone g ≠ []) (E : WCurve) : MapsTo g (cov E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val) [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] := by
  refine ⟨⟨(CRing.one KR).1, List.Mem.tail _ (List.Mem.head _), hone⟩,
    ⟨_, List.Mem.head _, ThreeNz.nz_O_O g n hg hg1 hone E⟩, ?_⟩
  intro tup htup _
  exact mem2 (fun tup => PropK g (valAt g tup ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1]) _ _
    (PropAt9.prop_O_O g n hg hg1 E) (prop6_O_O g n hg hg1 E) tup htup

/-- **The cover sends (O, P2) to P2 for affine P2.** -/
theorem maps_O_aff (hone : kone g ≠ []) (E : WCurve) (x2 y2 : Kt g) : MapsTo g (cov E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val) [x2.1, y2.1, (CRing.one KR).1] := by
  refine ⟨⟨(CRing.one KR).1, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), hone⟩,
    ⟨_, List.Mem.tail _ (List.Mem.head _), NzAt6.nz_O_aff g n hg hg1 hone E x2 y2⟩, ?_⟩
  intro tup htup _
  exact mem2 (fun tup => PropK g (valAt g tup ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)) [x2.1, y2.1, (CRing.one KR).1]) _ _
    (PropAt9.prop_O_aff g n hg hg1 E x2 y2) (PropAt6.prop_O_aff g n hg hg1 E x2 y2) tup htup

end

end MapsAtO

#print axioms MapsAtO.mem2
#print axioms MapsAtO.x36_O_O
#print axioms MapsAtO.y36_O_O
#print axioms MapsAtO.z36_O_O
#print axioms MapsAtO.prop6_O_O
#print axioms MapsAtO.cov
#print axioms MapsAtO.maps_O_O
#print axioms MapsAtO.maps_O_aff
