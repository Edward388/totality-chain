/-
  bsd/TrivUnit.lean — BSD goal T39F-E1c-5b (the second action clause of the trivial torsor): over
  K = Q[t]/(g), g monic of degree n + 1 with NF g, the cover cov E = [L9, L6] sends (O, c) to c itself for every
  representative c of every point of E(K): for c = [X : Y : 0] (then X = 0, Y ≠ 0) from maps_O_O and the second-slot
  move maps_O2; for c = [X : Y : Z], Z ≠ 0, from maps_O_aff at the affine point (x, y) with X = Z x, Y = Z y and the
  second-slot move maps_aff2; in both cases the target moves to c along proportionality (bsd/MapsProp.maps_of_prop).
    kelt3        the entries of a three-element list of K
    unit_rep     the statement for c = [X, Y, Z]
    act_unit     the second clause of IsTorsor for TrivAct.trivT
  Lean 4 core plus bsd/TrivAct, bsd/PtZero. Proofs by hand.
-/
import bsd.TrivAct
import bsd.PtZero

namespace TrivUnit
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale

theorem kelt3 (g : QP) (a b c : QP) (ha : KElt g a) (hb : KElt g b) (hc : KElt g c) : ∀ x, x ∈ [a, b, c] → KElt g x
  | _, .head _ => ha
  | _, .tail _ (.head _) => hb
  | _, .tail _ (.tail _ (.head _)) => hc
  | _, .tail _ (.tail _ (.tail _ h)) => nomatch h

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **The cover sends (O, c) to c for every representative c = [X, Y, Z] of a point of E(K).** -/
theorem unit_rep (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X Y Z : QP) (hc : PtE g E [X, Y, Z]) :
    MapsTo g (MapsAtO.cov E) (OK g ++ [X, Y, Z]) [X, Y, Z] := by
  have hX : KElt g X := hc.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hc.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  have hOK : ∀ x, x ∈ OK g → KElt g x :=
    kelt3 g _ _ _ (CRing.zero KR).2 (CRing.one KR).2 (CRing.zero KR).2
  match Z, hc with
  | [], hc =>
    have hev : evalK g (eqE E) [X, Y, []] = [] := hc.2 (eqE E) (List.Mem.head _)
    have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
    have hYn : Y ≠ [] := MapsAny.y_nz X Y h0 hc.1.2.2
    have pz := PropScale.prop_symm g n hg hg1 _ _ (PtZero.pt_zero g n hg hg1 hnf E X Y hc)
    have m := MapsSlot2.maps_O2 g n hg hg1 hnf ⟨Y, hY⟩ hYn [CRing.zero KR, CRing.one KR, CRing.zero KR] rfl
      (MapsAtO.cov E) (CovDeg.cov_deg E) (OK g) (MapsAtO.maps_O_O g n hg hg1 hone E)
    rw [h0] at pz ⊢
    exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ (OK g) [[], Y, []] hOK
      (kelt3 g _ _ _ (CRing.zero KR).2 hY (CRing.zero KR).2)
      (fun tup _ => MapsScale.val_K g n hg hg1 [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, ⟨Y, hY⟩,
        CRing.zero KR] tup) m pz ⟨Y, List.Mem.tail _ (List.Mem.head _), hYn⟩
  | z :: zs, hc =>
    have hZ : KElt g (z :: zs) := hc.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, _⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hc (fun h => nomatch h)
    have m : MapsTo g (MapsAtO.cov E)
        ([CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val ++ [kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs])
        [x, y, kone g] :=
      MapsSlot2.maps_aff2 g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h)
        [CRing.zero KR, CRing.one KR, CRing.zero KR] rfl (MapsAtO.cov E) (CovDeg.cov_deg E) _
        (MapsAtO.maps_O_aff g n hg hg1 hone E ⟨x, hx⟩ ⟨y, hy⟩)
    rw [← ex, ← ey] at m
    have pr := PropScale.prop_scale_r g n hg hg1 (z :: zs) [x, y, kone g] [x, y, kone g]
      (PtCases.prop_refl g n hg hg1 [x, y, kone g])
    have e : [x, y, kone g].map (fun a => kmul g a (z :: zs)) = [X, Y, z :: zs] := by
      show [kmul g x (z :: zs), kmul g y (z :: zs), kmul g (kone g) (z :: zs)] = [X, Y, z :: zs]
      rw [ex, ey, kmul_comm g n hg hg1 x (z :: zs), kmul_comm g n hg hg1 y (z :: zs),
        kmul_comm g n hg hg1 (kone g) (z :: zs), kmul_one g n hg hg1 (z :: zs) hZ]
    rw [e] at pr
    exact MapsProp.maps_of_prop g n hg hg1 hnf _ _ [x, y, kone g] [X, Y, z :: zs]
      (kelt3 g _ _ _ hx hy (CRing.one KR).2) hc.1.2.1
      (fun tup _ => MapsScale.val_K g n hg hg1 [CRing.zero KR, CRing.one KR, CRing.zero KR, ⟨X, hX⟩, ⟨Y, hY⟩,
        ⟨z :: zs, hZ⟩] tup) m pr hc.1.2.2

include hg hg1 in
/-- **The second clause of IsTorsor for the trivial torsor: mu(O, c) = c.** -/
theorem act_unit (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) :
    ∀ c, PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c → MapsTo g (TrivAct.trivT E).mu (OK g ++ c) c := by
  intro c hc
  have ⟨X, Y, Z, e⟩ := TrivAct.len3 c hc.1.1
  subst e
  exact unit_rep g n hg hg1 hnf hone E X Y Z hc

end

end TrivUnit

#print axioms TrivUnit.kelt3
#print axioms TrivUnit.unit_rep
#print axioms TrivUnit.act_unit
