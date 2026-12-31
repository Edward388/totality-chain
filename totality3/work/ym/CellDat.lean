/-
  ym/CellDat — T45, CL1-b3 (Band0, region of BandP, step 47m-15dk): **the data of a cell in ym/CellRep from two bounds with constants which do not depend on the cell**.
  For every y of the cell the sum over the grid is at most κ₁ j + r with some j of a set R (the Gaussian sums of one box, for all shifts); for every j of R and every configuration
  y' of the doubled box the sum there is at least κ₂ j², or the function of the cell is at most δ at y'.  Then the data of ym/CellRep are 2 κ₁ j and κ₂ j², where j is the
  largest of the finitely many numbers which occur, and the number j drops out of the last condition.
    top     one j for all points of a finite list
    data    **the data of the cell from m₀ (2 V κ₁)² ≤ λ V' κ₂**
  The two bounds are not proved here for the lattice; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellRep
import ym.CellHit

namespace CellDat

open YMChain QBinom UVRec
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open GridAve (Sg)
open CellRep (Da pk pk_t pk_i)

/-- **one number for all points of the list** -/
theorem top {Y : Type} (P : Y → Bool) (F : Y → Q) (R : Q → Prop) (κ r : Q) (κ0 : ratO.le ratR.zero κ) (H : ∀ y, P y = true → ∃ j, R j ∧ ratO.le (F y) (ratR.add (ratR.mul κ j) r)) :
    ∀ l : List Y, (∀ y, y ∈ l → P y = false) ∨ ∃ j, R j ∧ ∀ y, y ∈ l → P y = true → ratO.le (F y) (ratR.add (ratR.mul κ j) r) := by
  have mo : ∀ x j j', ratO.le j j' → ratO.le x (ratR.add (ratR.mul κ j) r) → ratO.le x (ratR.add (ratR.mul κ j') r) := fun x j j' h g =>
    ratO.le_trans _ _ _ g (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ κ0 (to_sub ratR ratO _ _ h)) (by lib_ring))
  intro l
  induction l with
  | nil => exact Or.inl (fun y h => by cases h)
  | cons b l ih =>
    have k : ∀ y, y ∈ b :: l → y = b ∨ y ∈ l := fun y h => by
      cases h with
      | head => exact Or.inl rfl
      | tail _ m => exact Or.inr m
    cases e : P b with
    | false =>
      cases ih with
      | inl g =>
        refine Or.inl (fun y h => ?_)
        cases k y h with
        | inl q =>
          rw [q]
          exact e
        | inr m => exact g y m
      | inr g =>
        obtain ⟨j, rj, g⟩ := g
        refine Or.inr ⟨j, rj, fun y h py => ?_⟩
        cases k y h with
        | inl q =>
          rw [q, e] at py
          exact Bool.noConfusion py
        | inr m => exact g y m py
    | true =>
      obtain ⟨j1, r1, f1⟩ := H b e
      cases ih with
      | inl g =>
        refine Or.inr ⟨j1, r1, fun y h py => ?_⟩
        cases k y h with
        | inl q =>
          rw [q]
          exact f1
        | inr m =>
          have n := g y m
          rw [py] at n
          exact Bool.noConfusion n
      | inr g =>
        obtain ⟨j, rj, g⟩ := g
        cases ratO.le_total j1 j with
        | inl c =>
          refine Or.inr ⟨j, rj, fun y h py => ?_⟩
          cases k y h with
          | inl q =>
            rw [q]
            exact mo _ _ _ c f1
          | inr m => exact g y m py
        | inr c =>
          refine Or.inr ⟨j1, r1, fun y h py => ?_⟩
          cases k y h with
          | inl q =>
            rw [q]
            exact f1
          | inr m => exact mo _ _ _ c (g y m py)

/-- **the data of the cell** -/
theorem data {Y Y' T T' P : Type} (l : List Y) (l' : List Y') (tr : T → Y → Y) (tr' : T' → Y' → Y') (f : Y → Q) (f' : Y' → Q) (X : List T) (X' : List T') (p : Y → Bool) (key : Y → Nat)
    (g : Y → Y → Q) (g' : P → Y' → Q) (r m0 lc V V' δ : Q) (c : P) (a : Y) (ha : a ∈ l) (pa : p a = true) (R : Q → Prop) (R0 : ∀ j, R j → ratO.le ratR.zero j)
    (κ1 κ2 : Q) (κ10 : ratO.le ratR.zero κ1) (κ20 : ratO.le ratR.zero κ2) (δ0 : ratO.le ratR.zero δ)
    (hU : ∀ y, p y = true → key a = key y → (∃ j, R j ∧ ratO.le (Sg tr f X y) (ratR.add (ratR.mul κ1 j) r)) ∧ ratO.le ratR.one (ratR.add (g a y) (g a y)))
    (g1 : ∀ y, ratO.le (g' c y) ratR.one) (s0 : ∀ y, ratO.le ratR.zero (Sg tr' f' X' y))
    (hL : ∀ j, R j → ∀ y, y ∈ l' → ratO.le (ratR.mul κ2 (ratR.mul j j)) (Sg tr' f' X' y) ∨ ratO.le (g' c y) δ)
    (num : ratO.le (ratR.mul m0 (ratR.mul (ratR.mul V (ratR.add κ1 κ1)) (ratR.mul V (ratR.add κ1 κ1)))) (ratR.mul lc (ratR.mul V' κ2))) :
    ∃ b, Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ a b := by
  cases top (fun y => pk (p y) (key y) (key a)) (fun y => Sg tr f X y) R κ1 r κ10 (fun y h => (hU y (pk_t _ _ _ h).1 (pk_t _ _ _ h).2.symm).1) l with
  | inl n =>
    have h : pk (p a) (key a) (key a) = false := n a ha
    rw [pk_i _ _ _ pa rfl] at h
    exact Bool.noConfusion h
  | inr n =>
    obtain ⟨j, rj, n⟩ := n
    have j0 := R0 j rj
    have jj := TwistGap.sq0 ratR ratO j
    have b20 := ratO.mul_nonneg _ _ κ20 jj
    refine ⟨(ratR.mul (ratR.add κ1 κ1) j, ratR.mul κ2 (ratR.mul j j), c), ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ κ10 κ10) j0, b20, fun y hy py ky => ?_, fun y hy => ?_, ?_⟩
    · have t := CellHit.dbl _ _ _ _ (ratO.mul_nonneg _ _ κ10 j0) (n y hy (pk_i _ _ _ py ky.symm)) (hU y py ky).2
      refine ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_)
      show ratR.add (ratR.mul (ratR.add (ratR.mul κ1 j) (ratR.mul κ1 j)) (g a y)) r = ratR.add (ratR.mul (ratR.mul (ratR.add κ1 κ1) j) (g a y)) r
      lib_ring
    · show ratO.le (ratR.mul (ratR.mul κ2 (ratR.mul j j)) (g' c y)) (ratR.add (Sg tr' f' X' y) (ratR.mul (ratR.mul κ2 (ratR.mul j j)) δ))
      cases hL j rj y hy with
      | inl q =>
        refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q) (ratO.mul_nonneg _ _ b20 (to_sub ratR ratO _ _ (g1 y)))) (ratO.mul_nonneg _ _ b20 δ0)) ?_
        generalize ratR.mul κ2 (ratR.mul j j) = b
        generalize Sg tr' f' X' y = s
        generalize g' c y = x
        lib_ring
      | inr q =>
        refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (s0 y) (ratO.mul_nonneg _ _ b20 (to_sub ratR ratO _ _ q))) ?_
        generalize ratR.mul κ2 (ratR.mul j j) = b
        generalize Sg tr' f' X' y = s
        generalize g' c y = x
        lib_ring
    · show ratO.le (ratR.mul m0 (ratR.mul (ratR.mul V (ratR.mul (ratR.add κ1 κ1) j)) (ratR.mul V (ratR.mul (ratR.add κ1 κ1) j)))) (ratR.mul lc (ratR.mul V' (ratR.mul κ2 (ratR.mul j j))))
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ jj (to_sub ratR ratO _ _ num)) ?_
      generalize ratR.add κ1 κ1 = k
      lib_ring

end CellDat
#print axioms CellDat.top
#print axioms CellDat.data
