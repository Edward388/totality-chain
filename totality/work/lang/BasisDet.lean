/-
  lang/BasisDet — T51 / G4 (b1) at all n, (sw4) tool: **a change of variables (x, y) ↦ (x u₁ + y w₁, x u₂ + y w₂) that
  carries a unimodular Hermitian form (a, b, c) to a unimodular form (a′, b′, c′) has determinant D = u₁ w₂ − u₂ w₁ = ±1,
  and is then a bijection of O² with inverse (X, Y) ↦ (D (X w₂ − Y w₁), D (Y u₁ − X u₂))**
  (HermChange.value + FormCoef.coef give the transformed coefficients, HermChange.det gives N D (ac − N b) = a′c′ − N b′).
    std1        N(x + B y) + N(y) is the form (1, B, N B + 1)
    det_one     N D = 1
    unit_det    D = ±1
    inv_l, inv_r
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.FormCoef
import lang.Unit11
import lang.JStabAsm
import lib.IntRing
import lib.RingTac

namespace BasisDet

open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add sub B)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem std1 (Bv x y : Int × Int) : en (add x (ml Bv y)) + en y = Hi 1 Bv (en Bv + 1) x y :=
  show ((((x.1) + (((Bv.1) * (y.1) - 3 * ((Bv.2) * (y.2)))))) * (((x.1) + (((Bv.1) * (y.1) - 3 * ((Bv.2) * (y.2)))))) + (((x.1) + (((Bv.1) * (y.1) - 3 * ((Bv.2) * (y.2)))))) * (((x.2) + (((Bv.1) * (y.2) + (Bv.2) * (y.1) + (Bv.2) * (y.2))))) + 3 * ((((x.2) + (((Bv.1) * (y.2) + (Bv.2) * (y.1) + (Bv.2) * (y.2))))) * (((x.2) + (((Bv.1) * (y.2) + (Bv.2) * (y.1) + (Bv.2) * (y.2))))))) + ((y.1) * (y.1) + (y.1) * (y.2) + 3 * ((y.2) * (y.2))) = (1) * ((x.1) * (x.1) + (x.1) * (x.2) + 3 * ((x.2) * (x.2))) + (2 * (((((x.1) + (x.2))) * (((Bv.1) * (y.1) - 3 * ((Bv.2) * (y.2)))) - 3 * (((-(x.2))) * (((Bv.1) * (y.2) + (Bv.2) * (y.1) + (Bv.2) * (y.2)))))) + (((((x.1) + (x.2))) * (((Bv.1) * (y.2) + (Bv.2) * (y.1) + (Bv.2) * (y.2))) + ((-(x.2))) * (((Bv.1) * (y.1) - 3 * ((Bv.2) * (y.2)))) + ((-(x.2))) * (((Bv.1) * (y.2) + (Bv.2) * (y.1) + (Bv.2) * (y.2)))))) + ((((Bv.1) * (Bv.1) + (Bv.1) * (Bv.2) + 3 * ((Bv.2) * (Bv.2))) + 1)) * ((y.1) * (y.1) + (y.1) * (y.2) + 3 * ((y.2) * (y.2))) by lib_int

theorem det_one (a : Int) (b : Int × Int) (c a' : Int) (b' : Int × Int) (c' : Int)
    (hE : a * c - en b = 1) (hE' : a' * c' - en b' = 1) (u1 u2 w1 w2 : Int × Int)
    (h : ∀ x y : Int × Int, Hi a b c (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2)) = Hi a' b' c' x y) :
    en (sub (ml u1 w2) (ml u2 w1)) = 1 := by
  have hv : ∀ x y : Int × Int, Hi (Hi a b c u1 u2) (B a b c u1 u2 w1 w2) (Hi a b c w1 w2) x y = Hi a' b' c' x y :=
    fun x y => (HermChange.value a b c u1 u2 w1 w2 x y).trans (h x y)
  have k := FormCoef.coef _ _ _ _ _ _ hv
  have d := HermChange.det a b c u1 u2 w1 w2
  rw [k.1, k.2.1, k.2.2, hE', hE] at d
  generalize en (sub (ml u1 w2) (ml u2 w1)) = E at d ⊢
  calc E = E * 1 := by lib_int
    _ = 1 := d.symm

theorem unit_det (a : Int) (b : Int × Int) (c a' : Int) (b' : Int × Int) (c' : Int)
    (hE : a * c - en b = 1) (hE' : a' * c' - en b' = 1) (u1 u2 w1 w2 : Int × Int)
    (h : ∀ x y : Int × Int, Hi a b c (add (ml x u1) (ml y w1)) (add (ml x u2) (ml y w2)) = Hi a' b' c' x y) :
    sub (ml u1 w2) (ml u2 w1) = (1, 0) ∨ sub (ml u1 w2) (ml u2 w1) = (-1, 0) :=
  Unit11.unit _ (det_one a b c a' b' c' hE hE' u1 u2 w1 w2 h)

theorem sub_ring (u1 u2 w1 w2 : Int × Int) :
    sub (ml u1 w2) (ml u2 w1) = (𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1)) := by
  rw [HermChange.r_sub, JStabAsm.ml_eq, JStabAsm.ml_eq]

theorem dd_one (D : Int × Int) (hD : D = (1, 0) ∨ D = (-1, 0)) : (𝕆).mul D D = (𝕆).one := by
  cases hD with
  | inl h =>
    rw [h]
    rfl
  | inr h =>
    rw [h]
    rfl

/-- **T ∘ S = id** for S (X, Y) = (D (X w₂ − Y w₁), D (Y u₁ − X u₂)), D = u₁ w₂ − u₂ w₁, D² = 1. -/
theorem inv_r (u1 u2 w1 w2 D X Y : Int × Int)
    (hD : D = (𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1))) (hdd : (𝕆).mul D D = (𝕆).one) :
    (𝕆).add ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul X w2) ((𝕆).neg ((𝕆).mul Y w1)))) u1)
        ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul Y u1) ((𝕆).neg ((𝕆).mul X u2)))) w1) = X ∧
    (𝕆).add ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul X w2) ((𝕆).neg ((𝕆).mul Y w1)))) u2)
        ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul Y u1) ((𝕆).neg ((𝕆).mul X u2)))) w2) = Y := by
  constructor
  · calc (𝕆).add ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul X w2) ((𝕆).neg ((𝕆).mul Y w1)))) u1)
          ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul Y u1) ((𝕆).neg ((𝕆).mul X u2)))) w1)
        = (𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1)))) X := by lib_ring
      _ = (𝕆).mul ((𝕆).mul D D) X := by rw [← hD]
      _ = X := by rw [hdd]; lib_ring
  · calc (𝕆).add ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul X w2) ((𝕆).neg ((𝕆).mul Y w1)))) u2)
          ((𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul Y u1) ((𝕆).neg ((𝕆).mul X u2)))) w2)
        = (𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1)))) Y := by lib_ring
      _ = (𝕆).mul ((𝕆).mul D D) Y := by rw [← hD]
      _ = Y := by rw [hdd]; lib_ring

/-- **S ∘ T = id.** -/
theorem inv_l (u1 u2 w1 w2 D x y : Int × Int)
    (hD : D = (𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1))) (hdd : (𝕆).mul D D = (𝕆).one) :
    (𝕆).mul D ((𝕆).add ((𝕆).mul ((𝕆).add ((𝕆).mul x u1) ((𝕆).mul y w1)) w2)
        ((𝕆).neg ((𝕆).mul ((𝕆).add ((𝕆).mul x u2) ((𝕆).mul y w2)) w1))) = x ∧
    (𝕆).mul D ((𝕆).add ((𝕆).mul ((𝕆).add ((𝕆).mul x u2) ((𝕆).mul y w2)) u1)
        ((𝕆).neg ((𝕆).mul ((𝕆).add ((𝕆).mul x u1) ((𝕆).mul y w1)) u2))) = y := by
  constructor
  · calc (𝕆).mul D ((𝕆).add ((𝕆).mul ((𝕆).add ((𝕆).mul x u1) ((𝕆).mul y w1)) w2)
          ((𝕆).neg ((𝕆).mul ((𝕆).add ((𝕆).mul x u2) ((𝕆).mul y w2)) w1)))
        = (𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1)))) x := by lib_ring
      _ = (𝕆).mul ((𝕆).mul D D) x := by rw [← hD]
      _ = x := by rw [hdd]; lib_ring
  · calc (𝕆).mul D ((𝕆).add ((𝕆).mul ((𝕆).add ((𝕆).mul x u2) ((𝕆).mul y w2)) u1)
          ((𝕆).neg ((𝕆).mul ((𝕆).add ((𝕆).mul x u1) ((𝕆).mul y w1)) u2)))
        = (𝕆).mul ((𝕆).mul D ((𝕆).add ((𝕆).mul u1 w2) ((𝕆).neg ((𝕆).mul u2 w1)))) y := by lib_ring
      _ = (𝕆).mul ((𝕆).mul D D) y := by rw [← hD]
      _ = y := by rw [hdd]; lib_ring

end BasisDet

#print axioms BasisDet.std1
#print axioms BasisDet.det_one
#print axioms BasisDet.unit_det
#print axioms BasisDet.sub_ring
#print axioms BasisDet.dd_one
#print axioms BasisDet.inv_r
#print axioms BasisDet.inv_l
