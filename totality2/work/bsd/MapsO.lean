/-
  bsd/MapsO.lean — BSD goal T39F-E1c-4 (the representatives of O): a cover of bihomogeneous tuples (first three
  variables the point of E) sending (O, c) = ([0 : 1 : 0], c) to w also sends ([0 : Y : 0], c) to w for every
  canonical Y ≠ 0 (bsd/MapsScale.maps_scale with t = Y on the point and u = 1 on c). With bsd/PtZero every point
  of E(K) with Z = 0 is of this form, so together with bsd/MapsRep (Z ≠ 0) every representative is covered.
    kmul_nil'    Y·0 = 0
    maps_O       the statement
  Lean 4 core plus bsd/MapsAff, bsd/PropScale. Proofs by hand.
-/
import bsd.MapsAff
import bsd.PropScale

namespace MapsO
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem kmul_nil' (Y : QP) : kmul g Y [] = [] :=
  (kmul_comm g n hg hg1 Y []).trans (PropScale.nil_kmul g n hg hg1 Y)

include hg hg1 in
/-- **A cover's value at O is its value at every [0 : Y : 0], Y ≠ 0.** -/
theorem maps_O (hnf : NF g) (Y : Kt g) (hY : Y.1 ≠ []) (C : List (Kt g)) (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + C.length))
    (w : List QP)
    (h : MapsTo g cover (([(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero] ++ C).map
      Subtype.val) w) :
    MapsTo g cover ([[], Y.1, []] ++ C.map Subtype.val) w := by
  have hone : kone g ≠ [] := kone_nz g n hg hg1 Y.1 Y.2 hY
  have m := maps_scale g n hg hg1 hnf Y (kRing g n hg hg1).one hY hone 3
    [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero] C rfl cover hdeg w h
  have e : [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero].map (fun v => kmul g Y.1 v.1)
        ++ C.map (fun v => kmul g (kRing g n hg hg1).one.1 v.1)
      = [[], Y.1, []] ++ C.map Subtype.val := by
    show [kmul g Y.1 [], kmul g Y.1 (kone g), kmul g Y.1 []] ++ C.map (fun v => kmul g (kone g) v.1) = _
    rw [MapsAff.map_one g n hg hg1 C, kmul_one g n hg hg1 Y.1 Y.2, kmul_nil' g n hg hg1 Y.1]
  rw [e] at m
  exact m

end

end MapsO

#print axioms MapsO.kmul_nil'
#print axioms MapsO.maps_O
