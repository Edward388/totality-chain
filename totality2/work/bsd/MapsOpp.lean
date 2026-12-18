/-
  bsd/MapsOpp.lean — BSD goal T39F-E1c-4 -13 (the opposite branch of the cover): for a number field K = Q[t]/(g)
  and an affine point P = (x, u) of E over K with s' = 2u + a1 x + a3 nonzero, the cover cov E = [L9, L6]
  (bsd/MapsAtO) sends the pair (P, -P), -P = (x, -u - a1 x - a3), to the point at infinity O = [0 : 1 : 0]:
    the six-term value is [0 : s'^3 : 0], nonzero and proportional to O (bsd/Opp6.nz_opp, prop_opp);
    the nine-term value has X = Z = 0 (bsd/Diag9K.x3_opp_k, z3_opp_k), so it is proportional to O (bsd/PropO).
    oxs        the point list of the pair (P, -P)
    neg_eq     the two spellings of -P agree
    nine_O     the nine-term value at (P, -P) is proportional to O
    maps_opp   the statement
  Lean 4 core plus bsd/Opp6, bsd/Diag9K, bsd/PropO, bsd/MapsAtO. Proofs by hand.
-/
import bsd.Opp6
import bsd.Diag9K
import bsd.PropO
import bsd.MapsAtO

namespace MapsOpp
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- The negative of (x, u) as spelled in bsd/Opp6. -/
def negY (E : WCurve) (x u : Kt g) : Kt g :=
  CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)))
    (CRing.neg KR (kofIntK g n hg hg1 E.a3))

/-- The point list of the pair (P, -P). -/
def oxs (E : WCurve) (x u : Kt g) : List QP :=
  [x, u, CRing.one KR, x, negY g n hg hg1 E x u, CRing.one KR].map Subtype.val

/-- **The two spellings of -P agree.** -/
theorem neg_eq (E : WCurve) (x u : Kt g) : negY g n hg hg1 E x u = Diag9K.yneg g n hg hg1 E x u := by
  show CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)))
      (CRing.neg KR (kofIntK g n hg hg1 E.a3))
    = CRing.neg KR (CRing.add KR (CRing.add KR u (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3))
  lib_ring

/-- **The nine-term value at (P, -P) is proportional to O.** -/
theorem nine_O (E : WCurve) (x u : Kt g) :
    PropK g (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] (oxs g n hg hg1 E x u)) (OK g) := by
  have hX : evalK g (LawTup9.tupX3 E) [x.1, u.1, kone g, x.1, (negY g n hg hg1 E x u).1, kone g] = [] := by
    rw [neg_eq g n hg hg1 E x u]
    exact Diag9K.x3_opp_k g n hg hg1 E x u
  have hZ : evalK g (LawTup9.tupZ3 E) [x.1, u.1, kone g, x.1, (negY g n hg hg1 E x u).1, kone g] = [] := by
    rw [neg_eq g n hg hg1 E x u]
    exact Diag9K.z3_opp_k g n hg hg1 E x u
  show PropK g [evalK g (LawTup9.tupX3 E) [x.1, u.1, kone g, x.1, (negY g n hg hg1 E x u).1, kone g],
    evalK g (LawTup9.tupY3 E) [x.1, u.1, kone g, x.1, (negY g n hg hg1 E x u).1, kone g],
    evalK g (LawTup9.tupZ3 E) [x.1, u.1, kone g, x.1, (negY g n hg hg1 E x u).1, kone g]] (OK g)
  rw [hX, hZ]
  exact PropO.prop_O g n hg hg1 _

/-- **The cover sends (P, -P) to O (opposite branch, s' nonzero).** -/
theorem maps_opp (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x u : Kt g)
    (hc : evalK g (eqE E) [x.1, u.1, kone g] = [])
    (hs : (CRing.add KR (CRing.add KR (CRing.add KR u u) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
      (kofIntK g n hg hg1 E.a3)).1 ≠ []) :
    MapsTo g (MapsAtO.cov E) (oxs g n hg hg1 E x u) (OK g) := by
  refine ⟨⟨kone g, List.Mem.tail _ (List.Mem.head _), hone⟩,
    ⟨_, List.Mem.tail _ (List.Mem.head _), Opp6.nz_opp g n hg hg1 hnf E x u hc hs⟩, ?_⟩
  intro tup htup hnz
  exact MapsAtO.mem2 (fun tup => NzK (valAt g tup (oxs g n hg hg1 E x u)) →
      PropK g (valAt g tup (oxs g n hg hg1 E x u)) (OK g)) _ _
    (fun _ => nine_O g n hg hg1 E x u) (fun _ => Opp6.prop_opp g n hg hg1 E x u hc) tup htup hnz

end

end MapsOpp

#print axioms MapsOpp.neg_eq
#print axioms MapsOpp.nine_O
#print axioms MapsOpp.maps_opp
