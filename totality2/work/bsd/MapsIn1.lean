/-
  bsd/MapsIn1.lean — BSD goal T39F-E1e-2 (the value of the cover does not depend on the representative of the first
  point): if [X', Y', Z'] and [X, Y, Z] are proportional nonzero vectors of canonical elements of K = Q[t]/(g), then
  X' = l X, Y' = l Y, Z' = l Z for some nonzero l in K (scale_ex: l = u'/u at a nonzero coordinate u, by the inverse
  of bsd/KInv), and a cover of bihomogeneous tuples sends ([X', Y', Z'], c) where it sends ([X, Y, Z], c)
  (bsd/MapsScale.maps_scale with the second block scaled by 1).
    scale_ex     a proportional vector is a multiple
    map_one      scaling a list by 1
    ext_of, one_ne
    maps_in1     the statement
  Lean 4 core plus bsd/MapsScale, bsd/KInv, bsd/TrivTor. Proofs by hand.
-/
import bsd.MapsScale
import bsd.KInv
import bsd.TrivTor
import hodge.IteHand

namespace MapsIn1
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **If u v' = v u' for v = X, Y, Z with u nonzero, then (X', Y', Z') = l (X, Y, Z) with l = u'/u.** -/
theorem scale_ex (hnf : NF g) (X Y Z X' Y' Z' u u' : Kt g) (hu : u.1 ≠ [])
    (h1 : CRing.mul KR u X' = CRing.mul KR X u') (h2 : CRing.mul KR u Y' = CRing.mul KR Y u')
    (h3 : CRing.mul KR u Z' = CRing.mul KR Z u') :
    ∃ l : Kt g, X' = CRing.mul KR l X ∧ Y' = CRing.mul KR l Y ∧ Z' = CRing.mul KR l Z := by
  obtain ⟨ι, hι⟩ := KInv.inv_ex g n hg hg1 hnf u hu
  have key : ∀ v v' : Kt g, CRing.mul KR u v' = CRing.mul KR v u' → v' = CRing.mul KR (CRing.mul KR ι u') v := by
    intro v v' h
    calc v' = CRing.mul KR (CRing.mul KR ι u) v' := by rw [hι]; lib_ring
      _ = CRing.mul KR ι (CRing.mul KR u v') := by lib_ring
      _ = CRing.mul KR ι (CRing.mul KR v u') := by rw [h]
      _ = CRing.mul KR (CRing.mul KR ι u') v := by lib_ring
  exact ⟨CRing.mul KR ι u', key X X' h1, key Y Y' h2, key Z Z' h3⟩

theorem map_one : ∀ C : List (Kt g), C.map (fun x => kmul g (CRing.one KR).1 x.1) = C.map Subtype.val
  | [] => rfl
  | c :: cs => by
    show kmul g (CRing.one KR).1 c.1 :: cs.map (fun x => kmul g (CRing.one KR).1 x.1) = c.1 :: cs.map Subtype.val
    have e : kmul g (CRing.one KR).1 c.1 = c.1 := congrArg Subtype.val (show CRing.mul KR (CRing.one KR) c = c by lib_ring)
    rw [e, map_one cs]

theorem ext_of (a b : Kt g) (h : a.1 = b.1) : a = b := Subtype.ext h

/-- **1 is nonzero in Q[t]/(g).** -/
theorem one_ne (hnf : NF g) : kone g ≠ [] := by
  have hl : [qI 1].length < g.length := hnf.2.1
  show pmodAux g ([qI 1].length + 1) [qI 1] ≠ []
  rw [TrivTor.pmodAux_succ]
  have e : pnorm [qI 1] = [qI 1] := rfl
  rw [e, IteHand.ite_t hl]
  intro h
  exact nomatch h

include hg hg1 in
/-- **The cover's value does not depend on the representative of the first point.** -/
theorem maps_in1 (hnf : NF g) (X Y Z X' Y' Z' : Kt g) (C : List (Kt g)) (hC : C.length = 3)
    (hP : NzK [X.1, Y.1, Z.1]) (hP' : NzK [X'.1, Y'.1, Z'.1]) (hpr : PropK g [X.1, Y.1, Z.1] [X'.1, Y'.1, Z'.1])
    (cover : List (List IPoly))
    (hdeg : ∀ tup, tup ∈ cover → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + 3))
    (w : List QP) (h : MapsTo g cover (([X, Y, Z] ++ C).map Subtype.val) w) :
    MapsTo g cover (([X', Y', Z'] ++ C).map Subtype.val) w := by
  have ex : ∃ l : Kt g, X' = CRing.mul KR l X ∧ Y' = CRing.mul KR l Y ∧ Z' = CRing.mul KR l Z := by
    obtain ⟨a, ha, han⟩ := hP
    cases ha with
    | head =>
      exact scale_ex g n hg hg1 hnf X Y Z X' Y' Z' X X' han (ext_of g _ _ (hpr 0 0)) (ext_of g _ _ (hpr 0 1))
        (ext_of g _ _ (hpr 0 2))
    | tail _ h' =>
      cases h' with
      | head =>
        exact scale_ex g n hg hg1 hnf X Y Z X' Y' Z' Y Y' han (ext_of g _ _ (hpr 1 0)) (ext_of g _ _ (hpr 1 1))
          (ext_of g _ _ (hpr 1 2))
      | tail _ h'' =>
        cases h'' with
        | head =>
          exact scale_ex g n hg hg1 hnf X Y Z X' Y' Z' Z Z' han (ext_of g _ _ (hpr 2 0)) (ext_of g _ _ (hpr 2 1))
            (ext_of g _ _ (hpr 2 2))
        | tail _ h3 => exact nomatch h3
  obtain ⟨l, eX, eY, eZ⟩ := ex
  have hl : l.1 ≠ [] := by
    intro hl0
    have l0 : l = CRing.zero KR := Subtype.ext hl0
    obtain ⟨a, ha, han⟩ := hP'
    apply han
    have z : ∀ v : Kt g, (CRing.mul KR l v).1 = [] := fun v => by
      rw [l0]
      exact congrArg Subtype.val (show CRing.mul KR (CRing.zero KR) v = CRing.zero KR by lib_ring)
    cases ha with
    | head => rw [eX]; exact z X
    | tail _ h' =>
      cases h' with
      | head => rw [eY]; exact z Y
      | tail _ h'' =>
        cases h'' with
        | head => rw [eZ]; exact z Z
        | tail _ h3 => exact nomatch h3
  have m := MapsScale.maps_scale g n hg hg1 hnf l (CRing.one KR) hl (one_ne g hnf) 3 [X, Y, Z] C rfl
    cover (by rw [hC]; exact hdeg) w h
  rw [map_one g n hg hg1 C] at m
  rw [eX, eY, eZ]
  exact m

end

end MapsIn1

#print axioms MapsIn1.scale_ex
#print axioms MapsIn1.map_one
#print axioms MapsIn1.ext_of
#print axioms MapsIn1.one_ne
#print axioms MapsIn1.maps_in1
