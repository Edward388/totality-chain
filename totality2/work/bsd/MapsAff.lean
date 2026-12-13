/-
  bsd/MapsAff.lean — BSD goal T39F-E1c-4 (from the affine representative): a cover of bihomogeneous tuples (first
  three variables the point of E) sending ([x : y : 1], c) to w also sends ([Zx : Zy : Z], c) to w for Z ≠ 0
  (bsd/MapsScale.maps_scale with t = Z on the point and u = 1 on c). With bsd/AffRep every representative with
  Z ≠ 0 is of this form.
    one_mulK, map_one    1·c = c on canonical vectors
    maps_aff             the statement
  Lean 4 core plus bsd/MapsScale. Proofs by hand.
-/
import bsd.MapsScale

namespace MapsAff
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain MapsScale PowNz

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem one_mulK (c : QP) (hc : KElt g c) : kmul g (kone g) c = c := by
  rw [kmul_comm g n hg hg1 (kone g) c]
  exact kmul_one g n hg hg1 c hc

include hg hg1 in
theorem map_one : ∀ C : List (Kt g), C.map (fun x => kmul g (kone g) x.1) = C.map Subtype.val
  | [] => rfl
  | c :: C => by
    show kmul g (kone g) c.1 :: C.map (fun x => kmul g (kone g) x.1) = c.1 :: C.map Subtype.val
    rw [one_mulK g n hg hg1 c.1 c.2, map_one C]

include hg hg1 in
/-- **A cover's value at [x : y : 1] is its value at [Zx : Zy : Z].** -/
theorem maps_aff (hnf : NF g) (Z x y : Kt g) (hZ : Z.1 ≠ []) (C : List (Kt g)) (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + C.length))
    (w : List QP) (h : MapsTo g cover (([x, y, (kRing g n hg hg1).one] ++ C).map Subtype.val) w) :
    MapsTo g cover ([kmul g Z.1 x.1, kmul g Z.1 y.1, Z.1] ++ C.map Subtype.val) w := by
  have hone : kone g ≠ [] := kone_nz g n hg hg1 Z.1 Z.2 hZ
  have m := maps_scale g n hg hg1 hnf Z (kRing g n hg hg1).one hZ hone 3 [x, y, (kRing g n hg hg1).one] C rfl
    cover hdeg w h
  have e : [x, y, (kRing g n hg hg1).one].map (fun v => kmul g Z.1 v.1)
        ++ C.map (fun v => kmul g (kRing g n hg hg1).one.1 v.1)
      = [kmul g Z.1 x.1, kmul g Z.1 y.1, Z.1] ++ C.map Subtype.val := by
    show [kmul g Z.1 x.1, kmul g Z.1 y.1, kmul g Z.1 (kone g)] ++ C.map (fun v => kmul g (kone g) v.1) = _
    rw [map_one g n hg hg1 C, kmul_one g n hg hg1 Z.1 Z.2]
  rw [e] at m
  exact m

end

end MapsAff

#print axioms MapsAff.one_mulK
#print axioms MapsAff.map_one
#print axioms MapsAff.maps_aff
