/-
  bsd/MapsAny.lean — BSD goal T39F-E1c-4 (every representative of every point): a cover of bihomogeneous tuples
  that sends (O, c) and every (affine point [x : y : 1] of E, c) to w sends (P, c) to w for every point
  P = [X : Y : Z] of E(K) as given, whatever its representative: Z = 0 gives X = 0, Y ≠ 0 (bsd/ZeroZ,
  bsd/MapsO); Z ≠ 0 gives P = Z·[x : y : 1] with (x, y) on the affine curve (bsd/AffPt, bsd/MapsAff).
    y_nz         a point [0 : Y : 0] of E(K) has Y ≠ 0
    maps_any     the statement
  Lean 4 core plus bsd/MapsO, bsd/AffPt. Proofs by hand.
-/
import bsd.MapsO
import bsd.AffPt
import bsd.ZeroZ

namespace MapsAny
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

theorem y_nz (X Y : QP) (h0 : X = []) (h : ∃ a, a ∈ [X, Y, []] ∧ a ≠ []) : Y ≠ [] := by
  intro hY
  obtain ⟨a, ha, hne⟩ := h
  rw [h0, hY] at ha
  cases ha with
  | head => exact hne rfl
  | tail _ h2 =>
    cases h2 with
    | head => exact hne rfl
    | tail _ h3 =>
      cases h3 with
      | head => exact hne rfl
      | tail _ h4 => exact nomatch h4

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **The value of a cover at any point of E(K), from O and the affine points.** -/
theorem maps_any (hnf : NF g) (E : WCurve) (X Y Z : QP) (hP : PtE g E [X, Y, Z]) (C : List (Kt g))
    (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + C.length))
    (w : List QP)
    (hO : MapsTo g cover (([(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero] ++ C).map
      Subtype.val) w)
    (hA : ∀ x y : Kt g, evalK g (eqE E) [x.1, y.1, kone g] = [] →
      MapsTo g cover (([x, y, (kRing g n hg hg1).one] ++ C).map Subtype.val) w) :
    MapsTo g cover ([X, Y, Z] ++ C.map Subtype.val) w := by
  have hX : KElt g X := hP.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hP.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  match Z, hP with
  | [], hP =>
    have hev : evalK g (eqE E) [X, Y, []] = [] := hP.2 (eqE E) (List.Mem.head _)
    have h0 : X = [] := ZeroZ.z0_x g n hg hg1 hnf E ⟨X, hX⟩ ⟨Y, hY⟩ hev
    have hYn : Y ≠ [] := y_nz X Y h0 hP.1.2.2
    rw [h0]
    exact MapsO.maps_O g n hg hg1 hnf ⟨Y, hY⟩ hYn C cover hdeg w hO
  | z :: zs, hP =>
    have hZ : KElt g (z :: zs) := hP.1.2.1 (z :: zs) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    obtain ⟨x, y, hx, hy, ex, ey, hev⟩ := AffPt.aff_pt g n hg hg1 hnf E X Y (z :: zs) hP (fun h => nomatch h)
    have m : MapsTo g cover ([kmul g (z :: zs) x, kmul g (z :: zs) y, z :: zs] ++ C.map Subtype.val) w :=
      MapsAff.maps_aff g n hg hg1 hnf ⟨z :: zs, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => nomatch h) C cover hdeg w
        (hA ⟨x, hx⟩ ⟨y, hy⟩ hev)
    rw [← ex, ← ey] at m
    exact m

end

end MapsAny

#print axioms MapsAny.y_nz
#print axioms MapsAny.maps_any
