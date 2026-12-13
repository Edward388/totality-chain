/-
  ym/DimGeo — T45C-CL1-G-c step 3 (every compact group): the dimension series of ym/ConeGapG is bounded once its
  terms decay geometrically along an enumeration of the irreducibles.  If the irreducibles i = 0, 1, 2, … (ordered
  by level) satisfy d_i² y^{l_i} ≤ B z^i with z + z ≤ 1, then
      Σ_{i<L} d_i² y^{l_i}  ≤  2B     (every L),
  so the cone bound of ym/ConeGapG becomes |Σ a_i χ_i| ≤ 2AB y^m on levels ≥ m.  The index-geometric hypothesis fits
  rank one (ym/DimSU2 is d_j = j + 1, l_j = j, z = 4y); for rank r ≥ 2 there are about l^r irreducibles of level l,
  so the sum has to be grouped by level (Σ_l y^l Σ_{λ of level l} d_λ² ≤ Σ_l B (wy)^l, Weyl growth) — a later step.
    geo_sumB   Σ_{i<L} B z^i ≤ 2B for z + z ≤ 1
    dim_geo    the bound above
    cone_geo   the cone bound with the dimension series bounded
  Lean 4 core only, no axioms.
-/
import ym.ConeGapG

namespace DimGeo

open YMChain LinkIntegral ExpProdE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem geo_sumB (h1 : O.le K.zero K.one) (B z : R) (hB : O.le K.zero B) (hz0 : O.le K.zero z)
    (hz : O.le (K.add z z) K.one) (L : Nat) :
    O.le (sumR K (fun i => K.mul B (pwR K z (0 + i))) L) (K.add B B) := by
  have ht : ∀ j, O.le K.zero (K.mul B (pwR K z (0 + j))) := fun j =>
    O.mul_nonneg _ _ hB (AreaLower.pw_nn K O z hz0 h1 _)
  have hr : ∀ j, O.le (K.add (K.mul B (pwR K z (0 + j + 1))) (K.mul B (pwR K z (0 + j + 1)))) (K.mul B (pwR K z (0 + j))) := by
    intro j
    have p := O.mul_nonneg _ _ hB (AreaLower.pw_nn K O z hz0 h1 (0 + j))
    have m := O.mul_le_mul_right _ _ _ hz p
    have e : K.mul (K.add z z) (K.mul B (pwR K z (0 + j))) =
        K.add (K.mul B (pwR K z (0 + j + 1))) (K.mul B (pwR K z (0 + j + 1))) := by
      show _ = K.add (K.mul B (K.mul (pwR K z (0 + j)) z)) (K.mul B (K.mul (pwR K z (0 + j)) z))
      generalize pwR K z (0 + j) = q; lib_ring
    rw [e, K.one_mul] at m; exact m
  have g : O.le (sumR K (fun i => K.mul B (pwR K z (0 + i))) L)
      (K.add (K.mul B (pwR K z 0)) (K.mul B (pwR K z 0))) :=
    ExpProdTail.geo_sum_le K O (fun i => K.mul B (pwR K z i)) 0 ht hr L
  have e0 : K.add (K.mul B (pwR K z 0)) (K.mul B (pwR K z 0)) = K.add B B := by
    show K.add (K.mul B K.one) (K.mul B K.one) = K.add B B; lib_ring
  rw [e0] at g; exact g

theorem dim_geo (h1 : O.le K.zero K.one) (B y z : R) (hB : O.le K.zero B) (hz0 : O.le K.zero z)
    (hz : O.le (K.add z z) K.one) (lev : Nat → Nat) (d : Nat → R)
    (hdec : ∀ i, O.le (K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) (K.mul B (pwR K z i))) (L : Nat) :
    O.le (sumR K (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) L) (K.add B B) := by
  have s := FusionCone.sumR_mono K O (fun i => K.mul (K.mul (d i) (d i)) (pwR K y (lev i)))
    (fun i => K.mul B (pwR K z (0 + i))) (fun i => by
      show O.le (K.mul (K.mul (d i) (d i)) (pwR K y (lev i))) (K.mul B (pwR K z (0 + i)))
      rw [Nat.zero_add]; exact hdec i) L
  exact O.le_trans _ _ _ s (geo_sumB K O h1 B z hB hz0 hz L)

/-- **cone ⇒ |Σ a_i χ_i| ≤ A y^m (2B)** for every compact group with geometric dimension decay -/
theorem cone_geo (h1 : O.le K.zero K.one) (A B y z : R) (hA : O.le K.zero A) (hB : O.le K.zero B)
    (hy0 : O.le K.zero y) (hz0 : O.le K.zero z) (hz : O.le (K.add z z) K.one) (m : Nat) (lev' : Nat → Nat)
    (d a χ : Nat → R) (hd : ∀ i, O.le K.zero (d i))
    (hdec : ∀ i, O.le (K.mul (K.mul (d i) (d i)) (pwR K y (lev' i))) (K.mul B (pwR K z i)))
    (ha0 : ∀ i, O.le K.zero (a i)) (ha : ∀ i, O.le (a i) (K.mul (K.mul A (d i)) (pwR K y (m + lev' i))))
    (hχ : ∀ i, O.le (K.neg (d i)) (χ i) ∧ O.le (χ i) (d i)) (L : Nat) :
    O.le (K.neg (K.mul A (K.mul (pwR K y m) (K.add B B)))) (sumR K (fun i => K.mul (a i) (χ i)) L) ∧
      O.le (sumR K (fun i => K.mul (a i) (χ i)) L) (K.mul A (K.mul (pwR K y m) (K.add B B))) := by
  obtain ⟨l, u⟩ := ConeGapG.cone_tail K O A y m lev' d a χ hd ha0 ha hχ L
  have ds := dim_geo K O h1 B y z hB hz0 hz lev' d hdec L
  have b := O.mul_le_mul_right _ _ _ ds (AreaLower.pw_nn K O y hy0 h1 m)
  rw [K.mul_comm _ (pwR K y m), K.mul_comm _ (pwR K y m)] at b
  have c := O.mul_le_mul_right _ _ _ b hA
  rw [K.mul_comm _ A, K.mul_comm _ A] at c
  exact ⟨O.le_trans _ _ _ (ConeGap.neg_le K O _ _ c) l, O.le_trans _ _ _ u c⟩

end DimGeo

#print axioms DimGeo.geo_sumB
#print axioms DimGeo.dim_geo
#print axioms DimGeo.cone_geo
