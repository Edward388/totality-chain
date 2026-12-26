/-
  hodge/ProdRem.lean — HODGE goal HC-T1d-2c-6d (the C^1 remainder of the Segre product coordinates): for two
  octahedral simplices s1, s2 of P^1 with the same number (at most five) of vertices, and coordinates i, j <= 1,
  the product z_i(t) w_j(t) of the coordinate maps (the Segre components of hodge/ProdMap, with s1 and s2 the two
  projections of a product simplex) has a quadratic remainder bound: there is L >= 0 with
      RemOn d (fv s1 i * fv s2 j) (fd s1 i * fv s2 j + fv s1 i * fd s2 j) L        (prod_rem)
  by the product rule hodge/LipProd.rem_mul with the value and derivative bounds of hodge/OctComp (bd_val,
  bd_der), the remainder bound 16 h^2 (rem_on) and the coordinate Lipschitz bound of hodge/OctLipB (lipb_of).
    l16_nn        16 >= 0
    prod_rem      the statement
  Lean 4 core plus hodge/OctComp, hodge/OctLipB. Proofs by hand.
-/
import hodge.OctComp
import hodge.OctLipB

namespace ProdRem
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap P1OctBump P1OctRem P1OctBox P1OctC1 GridBd LipProd OctComp

local notation "A" => ratR.add
local notation "M" => ratR.mul

theorem l16_nn : ratPos.nn L16 := ratPos.nn_sq _

/-- **The Segre product coordinates have a quadratic remainder bound.** -/
theorem prod_rem (s1 s2 : Simp) (h1 : s1.length ≤ 5) (hl : s2.length = s1.length) (i j : Nat) (hi : i ≤ 1)
    (hj : j ≤ 1) : ∃ L, ratPos.nn L ∧
      RemOn (s1.length - 1) (fmul (fv s1 i) (fv s2 j)) (dmul (fv s1 i) (fv s2 j) (fd s1 i) (fd s2 j)) L := by
  have h2 : s2.length ≤ 5 := by rw [hl]; exact h1
  obtain ⟨X, hX, bx⟩ := bd_val s1 h1
  obtain ⟨Y, hY, byv⟩ := bd_val s2 h2
  obtain ⟨D1, hD1, bd1⟩ := bd_der s1 h1
  obtain ⟨D2, hD2, bd2⟩ := bd_der s2 h2
  have r1 := rem_on s1 i hi
  have r2 := rem_on s2 j hj
  have bY := byv j hj
  have bd2' : ∀ b, b < s2.length - 1 → BdOn (s2.length - 1) (fd s2 j b) D2 := fun b hb => bd2 b hb j hj
  have lg := OctLipB.lipb_of (s2.length - 1) (fv s2 j) (fd s2 j) D2 L16 hD2 l16_nn bd2' r2
  rw [hl] at bY lg r2
  refine ⟨A (A (M L16 Y) (M X L16)) (M D1 (A D2 L16)), ?_, ?_⟩
  · exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ l16_nn hY) (ratPos.nn_mul _ _ hX l16_nn))
      (ratPos.nn_mul _ _ hD1 (ratPos.nn_add _ _ hD2 l16_nn))
  · exact rem_mul (s1.length - 1) (fv s1 i) (fv s2 j) (fd s1 i) (fd s2 j) X Y D1 (A D2 L16) L16 L16 hX hY hD1
      (ratPos.nn_add _ _ hD2 l16_nn) l16_nn l16_nn (bx i hi) bY (fun b hb => bd1 b hb i hi) lg r1 r2

end ProdRem

#print axioms ProdRem.l16_nn
#print axioms ProdRem.prod_rem
