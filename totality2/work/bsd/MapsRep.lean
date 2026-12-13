/-
  bsd/MapsRep.lean — BSD goal T39F-E1c-4 (any representative with Z ≠ 0): if a cover of bihomogeneous tuples sends
  every affine representative ([x : y : 1], c) of the point to w, it sends ([X : Y : Z], c) to w for any canonical
  X, Y and canonical Z ≠ 0 (bsd/AffRep.aff_rep writes X = Z·x, Y = Z·y; bsd/MapsAff.maps_aff moves the value).
    maps_rep    the statement
  Lean 4 core plus bsd/MapsAff, bsd/AffRep. Proofs by hand.
-/
import bsd.MapsAff
import bsd.AffRep

namespace MapsRep
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **A cover's value at an affine representative is its value at every representative with Z ≠ 0.** -/
theorem maps_rep (hnf : NF g) (X Y Z : QP) (hX : KElt g X) (hY : KElt g Y) (hZ : KElt g Z) (hZn : Z ≠ [])
    (C : List (Kt g)) (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + C.length))
    (w : List QP)
    (h : ∀ x y : Kt g, X = kmul g Z x.1 → Y = kmul g Z y.1 →
      MapsTo g cover (([x, y, (kRing g n hg hg1).one] ++ C).map Subtype.val) w) :
    MapsTo g cover ([X, Y, Z] ++ C.map Subtype.val) w := by
  obtain ⟨x, y, hx, hy, ex, ey⟩ := AffRep.aff_rep g n hg hg1 hnf X Y Z hX hY hZ hZn
  have m : MapsTo g cover ([kmul g Z x, kmul g Z y, Z] ++ C.map Subtype.val) w :=
    MapsAff.maps_aff g n hg hg1 hnf ⟨Z, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩ hZn C cover hdeg w (h ⟨x, hx⟩ ⟨y, hy⟩ ex ey)
  rw [← ex, ← ey] at m
  exact m

end

end MapsRep

#print axioms MapsRep.maps_rep
