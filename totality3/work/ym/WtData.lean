/-
  ym/WtData — T45, CL1-b3 (Band0, region of BandP, step 47m-15ep): **the data of a cell for the weighted comparison**.
  ym/WtLoss asks for one number J for every cell.  Here it comes from two facts at one configuration y:
    box 1    the grid sum of the weight is at most κ₁ j + r for some j of the set R, or the function of the cell is so small that the product is at most e
    box 2    κ₂ j² is at most the grid sum of the weight, or the function of the cell is at most δ
    top      **the largest j over the list**
    data     **the data of the cell**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.WtLoss

namespace WtData

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open GridAve (Sg)
open WtLoss (mn an sb Dw)

/-- **the largest j** -/
theorem top {Y : Type} (F : Y → Q) (E : Y → Prop) (R : Q → Prop) (R0 : ∀ j, R j → ratO.le ratR.zero j) (κ r : Q) (κ0 : ratO.le ratR.zero κ) : ∀ l : List Y, (∀ y, y ∈ l → (∃ j, R j ∧ ratO.le (F y) (ratR.add (ratR.mul κ j) r)) ∨ E y) →
    ∃ J, (J = ratR.zero ∨ R J) ∧ ∀ y, y ∈ l → ratO.le (F y) (ratR.add (ratR.mul κ J) r) ∨ E y
  | [], _ => ⟨ratR.zero, Or.inl rfl, fun _ h => nomatch h⟩
  | a :: l, H => by
    obtain ⟨J, hJ, h⟩ := top F E R R0 κ r κ0 l (fun y hy => H y (List.Mem.tail _ hy))
    cases H a (List.Mem.head _) with
    | inr e =>
      exact ⟨J, hJ, fun y hy => by
        cases hy with
        | head => exact Or.inr e
        | tail _ k => exact h y k⟩
    | inl e =>
      obtain ⟨j, rj, hj⟩ := e
      have up : ∀ (x p q : Q), ratO.le p q → ratO.le x (ratR.add (ratR.mul κ p) r) → ratO.le x (ratR.add (ratR.mul κ q) r) := fun x p q k t =>
        ratO.le_trans _ _ _ t (of_cert ratR ratO _ _ _ (mn κ0 (sb k)) (by lib_ring))
      cases ratO.le_total j J with
      | inl q => exact ⟨J, hJ, fun y hy => by
          cases hy with
          | head => exact Or.inl (up _ _ _ q hj)
          | tail _ k => exact h y k⟩
      | inr q => exact ⟨j, Or.inr rj, fun y hy => by
          cases hy with
          | head => exact Or.inl hj
          | tail _ k =>
            cases h y k with
            | inl t => exact Or.inl (up _ _ _ q t)
            | inr t => exact Or.inr t⟩

/-- **the data** -/
theorem data {Y Y' T T' P : Type} (l : List Y) (l' : List Y') (tr : T → Y → Y) (tr' : T' → Y' → Y') (f : Y → Q) (f' : Y' → Q) (X : List T) (X' : List T')
    (g : Y → Y → Q) (g' : P → Y' → Q) (κ1 κ2 r e δ : Q) (a : Y) (c : P) (R : Q → Prop) (R0 : ∀ j, R j → ratO.le ratR.zero j)
    (κ10 : ratO.le ratR.zero κ1) (κ20 : ratO.le ratR.zero κ2) (r0 : ratO.le ratR.zero r) (e0 : ratO.le ratR.zero e) (δ0 : ratO.le ratR.zero δ)
    (g0 : ∀ y, ratO.le ratR.zero (g a y)) (g0' : ∀ y, ratO.le ratR.zero (g' c y)) (s0 : ∀ y, ratO.le ratR.zero (Sg tr' f' X' y))
    (hU : ∀ y, y ∈ l → (∃ j, R j ∧ ratO.le (Sg tr f X y) (ratR.add (ratR.mul κ1 j) r)) ∨ ratO.le (ratR.mul (g a y) (Sg tr f X y)) e)
    (hL : ∀ j, R j → ∀ y, y ∈ l' → ratO.le (ratR.mul κ2 (ratR.mul j j)) (Sg tr' f' X' y) ∨ ratO.le (g' c y) δ) :
    ∃ b, Dw l l' tr tr' f f' X X' g g' κ1 κ2 r e δ a b := by
  obtain ⟨J, hJ, h⟩ := top (Sg tr f X) (fun y => ratO.le (ratR.mul (g a y) (Sg tr f X y)) e) R R0 κ1 r κ10 l hU
  have J0 : ratO.le ratR.zero J := by
    cases hJ with
    | inl z =>
      rw [z]
      exact ratO.le_refl _
    | inr z => exact R0 J z
  refine ⟨(J, c), J0, fun y hy => ?_, fun y hy => ?_⟩
  · show ratO.le (ratR.mul (g a y) (Sg tr f X y)) (ratR.add (ratR.mul (ratR.add (ratR.mul κ1 J) r) (g a y)) e)
    have m0 := mn (an (mn κ10 J0) r0) (g0 y)
    cases h y hy with
    | inl t =>
      refine of_cert ratR ratO _ _ _ (an (mn (g0 y) (sb t)) e0) ?_
      generalize Sg tr f X y = s
      generalize g a y = x
      lib_ring
    | inr t =>
      refine of_cert ratR ratO _ _ _ (an (sb t) m0) ?_
      generalize Sg tr f X y = s
      generalize g a y = x
      lib_ring
  · show ratO.le (ratR.mul (ratR.mul κ2 (ratR.mul J J)) (g' c y)) (ratR.add (ratR.mul (g' c y) (Sg tr' f' X' y)) (ratR.mul (ratR.mul κ2 (ratR.mul J J)) δ))
    have q0 := mn κ20 (mn J0 J0)
    have m0 := mn (g0' y) (s0 y)
    have k : ratO.le (ratR.mul κ2 (ratR.mul J J)) (Sg tr' f' X' y) ∨ ratO.le (g' c y) δ := by
      cases hJ with
      | inl z =>
        rw [z]
        exact Or.inl (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (s0 y))
      | inr z => exact hL J z y hy
    cases k with
    | inl t =>
      refine of_cert ratR ratO _ _ _ (an (mn (g0' y) (sb t)) (mn q0 δ0)) ?_
      generalize Sg tr' f' X' y = s
      generalize g' c y = x
      lib_ring
    | inr t =>
      refine of_cert ratR ratO _ _ _ (an (mn q0 (sb t)) m0) ?_
      generalize Sg tr' f' X' y = s
      generalize g' c y = x
      lib_ring

end WtData
#print axioms WtData.top
#print axioms WtData.data
