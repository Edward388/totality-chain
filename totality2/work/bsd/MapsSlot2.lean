/-
  bsd/MapsSlot2.lean — BSD goal T39F-E1c-4 (the representatives of the second point): the transports of
  bsd/MapsAff, bsd/MapsRep and bsd/MapsO for the point in the second slot of a pair. For a cover of bihomogeneous
  tuples in (first point, second point) with both points in P^2:
    maps_aff2   the value at (c, [x : y : 1]) is the value at (c, [Zx : Zy : Z]) for canonical Z nonzero
    maps_rep2   the value at every affine representative (c, [x : y : 1]) is the value at (c, [X : Y : Z]), Z nonzero
    maps_O2     the value at (c, [0 : 1 : 0]) is the value at (c, [0 : Y : 0]) for canonical Y nonzero
  Each is bsd/MapsScale.maps_scale with the scale 1 on the first point.
  Lean 4 core plus bsd/MapsRep, bsd/MapsO. Proofs by hand.
-/
import bsd.MapsRep
import bsd.MapsO

namespace MapsSlot2
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **A cover's value at (c, [x : y : 1]) is its value at (c, [Zx : Zy : Z]).** -/
theorem maps_aff2 (hnf : NF g) (Z x y : Kt g) (hZ : Z.1 ≠ []) (C : List (Kt g)) (hC : C.length = 3)
    (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + 3))
    (w : List QP) (h : MapsTo g cover ((C ++ [x, y, (kRing g n hg hg1).one]).map Subtype.val) w) :
    MapsTo g cover (C.map Subtype.val ++ [kmul g Z.1 x.1, kmul g Z.1 y.1, Z.1]) w := by
  have hone : kone g ≠ [] := kone_nz g n hg hg1 Z.1 Z.2 hZ
  have m := maps_scale g n hg hg1 hnf (kRing g n hg hg1).one Z hone hZ 3 C [x, y, (kRing g n hg hg1).one] hC
    cover hdeg w h
  have e : C.map (fun v => kmul g (kRing g n hg hg1).one.1 v.1)
        ++ [x, y, (kRing g n hg hg1).one].map (fun v => kmul g Z.1 v.1)
      = C.map Subtype.val ++ [kmul g Z.1 x.1, kmul g Z.1 y.1, Z.1] := by
    show C.map (fun v => kmul g (kone g) v.1) ++ [kmul g Z.1 x.1, kmul g Z.1 y.1, kmul g Z.1 (kone g)] = _
    rw [MapsAff.map_one g n hg hg1 C, kmul_one g n hg hg1 Z.1 Z.2]
  rw [e] at m
  exact m

include hg hg1 in
/-- **A cover's value at the affine representatives of the second point is its value at (c, [X : Y : Z]).** -/
theorem maps_rep2 (hnf : NF g) (X Y Z : QP) (hX : KElt g X) (hY : KElt g Y) (hZ : KElt g Z) (hZn : Z ≠ [])
    (C : List (Kt g)) (hC : C.length = 3) (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + 3))
    (w : List QP)
    (h : ∀ x y : Kt g, X = kmul g Z x.1 → Y = kmul g Z y.1 →
      MapsTo g cover ((C ++ [x, y, (kRing g n hg hg1).one]).map Subtype.val) w) :
    MapsTo g cover (C.map Subtype.val ++ [X, Y, Z]) w := by
  obtain ⟨x, y, hx, hy, ex, ey⟩ := AffRep.aff_rep g n hg hg1 hnf X Y Z hX hY hZ hZn
  have m : MapsTo g cover (C.map Subtype.val ++ [kmul g Z x, kmul g Z y, Z]) w :=
    maps_aff2 g n hg hg1 hnf ⟨Z, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ hZn C hC cover hdeg w (h ⟨x, hx⟩ ⟨y, hy⟩ ex ey)
  rw [← ex, ← ey] at m
  exact m

include hg hg1 in
/-- **A cover's value at (c, O) is its value at (c, [0 : Y : 0]), Y ≠ 0.** -/
theorem maps_O2 (hnf : NF g) (Y : Kt g) (hY : Y.1 ≠ []) (C : List (Kt g)) (hC : C.length = 3)
    (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + 3))
    (w : List QP)
    (h : MapsTo g cover ((C ++ [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero]).map
      Subtype.val) w) :
    MapsTo g cover (C.map Subtype.val ++ [[], Y.1, []]) w := by
  have hone : kone g ≠ [] := kone_nz g n hg hg1 Y.1 Y.2 hY
  have m := maps_scale g n hg hg1 hnf (kRing g n hg hg1).one Y hone hY 3 C
    [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero] hC cover hdeg w h
  have e : C.map (fun v => kmul g (kRing g n hg hg1).one.1 v.1)
        ++ [(kRing g n hg hg1).zero, (kRing g n hg hg1).one, (kRing g n hg hg1).zero].map (fun v => kmul g Y.1 v.1)
      = C.map Subtype.val ++ [[], Y.1, []] := by
    show C.map (fun v => kmul g (kone g) v.1) ++ [kmul g Y.1 [], kmul g Y.1 (kone g), kmul g Y.1 []] = _
    rw [MapsAff.map_one g n hg hg1 C, kmul_one g n hg hg1 Y.1 Y.2, MapsO.kmul_nil' g n hg hg1 Y.1]
  rw [e] at m
  exact m

end

end MapsSlot2

#print axioms MapsSlot2.maps_aff2
#print axioms MapsSlot2.maps_rep2
#print axioms MapsSlot2.maps_O2
