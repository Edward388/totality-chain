/-
  bsd/AffUniq.lean — BSD goal T39F-E1c-4 -7 (the affine addition relation determines the sum): over
  K = Q[t]/(g) with g irreducible, for two affine points of E, any two values R, R' with AffAddK
  (stmt/bsdf/Sha) are proportional. In the O case both are proportional to O; otherwise the slope lam is unique
  (lam D = e with D nonzero: D = x2 - x1, or D = 2 y1 + a1 x1 + a3 = s when x1 = x2, y2 = y1 by bsd/TanLam), so
  both are proportional to the same [x3 : y3 : 1]. With bsd/AffBr this turns AddRelK into a MapsTo statement.
    nil_cases    a list is empty or not
    lam_cancel   a D = b D with D nonzero gives a = b (bsd/KInv.inv_ex)
    elt3         entries of a three-term list of canonical elements
    sumV         the vector [x3 : y3 : 1] of AffAddK for the slope lam
    aff_uniq     the statement
  Lean 4 core plus bsd/AffSplit, bsd/TanLam, bsd/PropTrans, bsd/PropScale, bsd/KInv. Proofs by hand.
-/
import bsd.AffSplit
import bsd.TanLam
import bsd.PropTrans
import bsd.PropScale
import bsd.KInv

namespace AffUniq
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

/-- A list is empty or not. -/
theorem nil_cases {α : Type} : ∀ l : List α, l = [] ∨ ¬ l = []
  | [] => Or.inl rfl
  | _ :: _ => Or.inr (fun h => by cases h)

/-- Entries of a three-term list of canonical elements are canonical. -/
theorem elt3 (g a b c : QP) (ha : KElt g a) (hb : KElt g b) (hc : KElt g c) :
    ∀ x, x ∈ [a, b, c] → KElt g x := fun x hx => by
  cases hx with
  | head _ => exact ha
  | tail _ h =>
    cases h with
    | head _ => exact hb
    | tail _ h =>
      cases h with
      | head _ => exact hc
      | tail _ h => exact nomatch h

/-- The vector [x3 : y3 : 1] of AffAddK for the slope lam. -/
def sumV (g : QP) (E : WCurve) (x1 y1 x2 lam : QP) : List QP :=
  let c := kofInt g
  let nu := kadd g y1 (kneg g (kmul g lam x1))
  let x3 := kadd g (kadd g (kadd g (kadd g (kmul g lam lam) (kmul g (c E.a1) lam)) (kneg g (c E.a2)))
    (kneg g x1)) (kneg g x2)
  let y3 := kadd g (kadd g (kneg g (kmul g (kadd g lam (c E.a1)) x3)) (kneg g nu)) (kneg g (c E.a3))
  [x3, y3, kone g]

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **Cancellation by a nonzero element.** -/
theorem lam_cancel (hnf : NF g) (a b D : Kt g) (hD : D.1 ≠ []) (h : CRing.mul KR a D = CRing.mul KR b D) :
    a = b := by
  obtain ⟨i, hi⟩ := KInv.inv_ex g n hg hg1 hnf D hD
  calc a = CRing.mul KR (CRing.mul KR a D) i := by
        rw [show CRing.mul KR (CRing.mul KR a D) i = CRing.mul KR a (CRing.mul KR i D) by lib_ring, hi]
        lib_ring
    _ = CRing.mul KR (CRing.mul KR b D) i := by rw [h]
    _ = b := by
        rw [show CRing.mul KR (CRing.mul KR b D) i = CRing.mul KR b (CRing.mul KR i D) by lib_ring, hi]
        lib_ring

include hg hg1 in
theorem sumV_elt (E : WCurve) (x1 y1 x2 lam : QP) : ∀ a, a ∈ sumV g E x1 y1 x2 lam → KElt g a :=
  elt3 g _ _ _ (kadd_K g n hg hg1 _ _) (kadd_K g n hg hg1 _ _) (kone_K g n hg hg1)

include hg hg1 in
/-- **Two values of the affine addition relation are proportional.** -/
theorem aff_uniq (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (R R' : List QP) (hR : ∀ a, a ∈ R → KElt g a) (hR' : ∀ a, a ∈ R' → KElt g a)
    (hA : AffAddK g E x1.1 y1.1 x2.1 y2.1 R) (hA' : AffAddK g E x1.1 y1.1 x2.1 y2.1 R') : PropK g R R' := by
  have via : ∀ V : List QP, (∀ a, a ∈ V → KElt g a) → ∀ k, nthD V k [] ≠ [] →
      PropK g R V → PropK g R' V → PropK g R R' := fun V hV k hk p p' =>
    PropTrans.prop_trans g n hg hg1 hnf R V R' hR hV hR' k hk p (PropScale.prop_symm g n hg hg1 R' V p')
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hd =>
    have hn : ¬ (x1.1 = x2.1 ∧
        kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :=
      fun h => hd h.1
    obtain ⟨lam, hl, hb, hp⟩ := hA.2 hn
    obtain ⟨lam', hl', hb', hp'⟩ := hA'.2 hn
    have e1 : kmul g lam (kadd g x2.1 (kneg g x1.1)) = kadd g y2.1 (kneg g y1.1) := by
      cases hb with
      | inl h => exact h.2
      | inr h => exact absurd h.1 hd
    have e1' : kmul g lam' (kadd g x2.1 (kneg g x1.1)) = kadd g y2.1 (kneg g y1.1) := by
      cases hb' with
      | inl h => exact h.2
      | inr h => exact absurd h.1 hd
    have hD : (CRing.add KR x2 (CRing.neg KR x1)).1 ≠ [] := fun h0 =>
      hd (congrArg Subtype.val (AffSplit.eq_of_sub g n hg hg1 x1 x2 (Subtype.ext h0))).symm
    have el : (⟨lam, hl⟩ : Kt g) = ⟨lam', hl'⟩ :=
      lam_cancel g n hg hg1 hnf _ _ _ hD (Subtype.ext (e1.trans e1'.symm))
    have ell : lam = lam' := congrArg Subtype.val el
    subst ell
    exact via (sumV g E x1.1 y1.1 x2.1 lam) (sumV_elt g n hg hg1 E x1.1 y1.1 x2.1 lam) 2 hone hp hp'
  | inl he =>
    have hx : x1.1 = x2.1 := congrArg Subtype.val he
    cases nil_cases (kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3)) with
    | inl hs =>
      exact via (OK g) (elt3 g _ _ _ (nil_K g n hg hg1) (kone_K g n hg hg1) (nil_K g n hg hg1)) 1 hone
        (hA.1 ⟨hx, hs⟩) (hA'.1 ⟨hx, hs⟩)
    | inr hsn =>
      have hn : ¬ (x1.1 = x2.1 ∧
          kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :=
        fun h => hsn h.2
      obtain ⟨ey, -⟩ := TanLam.tan_lam g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hx hsn
      obtain ⟨lam, hl, hb, hp⟩ := hA.2 hn
      obtain ⟨lam', hl', hb', hp'⟩ := hA'.2 hn
      have e1 : kmul g lam (kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3))
          = kadd g (kadd g (kadd g (kmul g (kofInt g 3) (kmul g x1.1 x1.1))
              (kmul g (kofInt g (2 * E.a2)) x1.1)) (kofInt g E.a4)) (kneg g (kmul g (kofInt g E.a1) y1.1)) := by
        cases hb with
        | inl h => exact absurd hx h.1
        | inr h => exact h.2
      have e1' : kmul g lam' (kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3))
          = kadd g (kadd g (kadd g (kmul g (kofInt g 3) (kmul g x1.1 x1.1))
              (kmul g (kofInt g (2 * E.a2)) x1.1)) (kofInt g E.a4)) (kneg g (kmul g (kofInt g E.a1) y1.1)) := by
        cases hb' with
        | inl h => exact absurd hx h.1
        | inr h => exact h.2
      have eDS : CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 2) y1)
            (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1)) (kofIntK g n hg hg1 E.a3)
          = CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2))
            (kofIntK g n hg hg1 E.a3) := by
        subst y2
        subst x2
        rw [kofIntK_castZ g n hg hg1 2]
        lib_ring
      have hD : (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 2) y1)
            (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1)) (kofIntK g n hg hg1 E.a3)).1 ≠ [] := fun h0 =>
        hsn ((congrArg Subtype.val eDS).symm.trans h0)
      have el : (⟨lam, hl⟩ : Kt g) = ⟨lam', hl'⟩ :=
        lam_cancel g n hg hg1 hnf _ _ _ hD (Subtype.ext (e1.trans e1'.symm))
      have ell : lam = lam' := congrArg Subtype.val el
      subst ell
      exact via (sumV g E x1.1 y1.1 x2.1 lam) (sumV_elt g n hg hg1 E x1.1 y1.1 x2.1 lam) 2 hone hp hp'

end

end AffUniq

#print axioms AffUniq.nil_cases
#print axioms AffUniq.elt3
#print axioms AffUniq.sumV
#print axioms AffUniq.lam_cancel
#print axioms AffUniq.sumV_elt
#print axioms AffUniq.aff_uniq
