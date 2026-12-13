/-
  ym/DimSU2 — T45C-CL1-G-c step 2 (SU(2) instance): the dimension series of ym/ConeGapG is bounded.  For SU(2)
  the irreducibles have dimension d_j = j + 1 at level j, and with x = 4y, x + x ≤ 1:
      Σ_{j<L} (j+1)² y^j  ≤  2      (every L),
  since (j+1)² ≤ 4^j (ym/ConeBound.cN_le_pow2) and the geometric terms halve (ym/ExpProdTail.geo_sum_le).
    term_le    (j+1)² y^j ≤ (4y)^j
    dim_sum    the bound above
    act_su2    with ym/ConeGapG.cone_tail: |Σ a_j χ_j| ≤ 2 A y^m (the SU(2) form of ym/ConeGap.activity)
  Lean 4 core only, no axioms.
-/
import ym.ConeGapG

namespace DimSU2

open YMChain LinkIntegral ExpProdE SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem term_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (j : Nat) :
    O.le (K.mul (K.mul (cN K (j + 1)) (cN K (j + 1))) (pwR K y j))
      (pwR K (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) y) j) := by
  have two0 : O.le K.zero (SU2Strong4D.two K) := by
    have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have c := ConeBound.cN_le_pow2 K O h1 j
  have cn := SU2CharExp.cN_nn K O h1 (j + 1)
  have p2 := AreaLower.pw_nn K O (SU2Strong4D.two K) two0 h1 j
  have py := AreaLower.pw_nn K O y hy0 h1 j
  have a := ConeGap.le_mul_both K O _ _ _ _ p2 cn c c
  have b := O.mul_le_mul_right _ _ _ a py
  rw [GKS2.pwR_mul, GKS2.pwR_mul]
  exact b

theorem dim_sum (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y)
    (hx : O.le (K.add (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) y)
      (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) y)) K.one) (L : Nat) :
    O.le (sumR K (fun j => K.mul (K.mul (cN K (j + 1)) (cN K (j + 1))) (pwR K y j)) L) (K.add K.one K.one) := by
  have two0 : O.le K.zero (SU2Strong4D.two K) := by
    have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  generalize ex : K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) y = x at hx
  have hx0 : O.le K.zero x := by
    rw [← ex]; exact O.mul_nonneg _ _ (O.mul_nonneg _ _ two0 two0) hy0
  have s := FusionCone.sumR_mono K O (fun j => K.mul (K.mul (cN K (j + 1)) (cN K (j + 1))) (pwR K y j)) (fun j => pwR K x (0 + j))
    (fun j => by
      show O.le (K.mul (K.mul (cN K (j + 1)) (cN K (j + 1))) (pwR K y j)) (pwR K x (0 + j))
      rw [Nat.zero_add, ← ex]; exact term_le K O h1 y hy0 j) L
  have ht : ∀ j, O.le K.zero (pwR K x (0 + j)) := fun j => AreaLower.pw_nn K O x hx0 h1 _
  have hr : ∀ j, O.le (K.add (pwR K x (0 + j + 1)) (pwR K x (0 + j + 1))) (pwR K x (0 + j)) := by
    intro j
    have m := O.mul_le_mul_right _ _ _ hx (AreaLower.pw_nn K O x hx0 h1 (0 + j))
    have e : K.mul (K.add x x) (pwR K x (0 + j)) = K.add (pwR K x (0 + j + 1)) (pwR K x (0 + j + 1)) := by
      show _ = K.add (K.mul (pwR K x (0 + j)) x) (K.mul (pwR K x (0 + j)) x)
      generalize pwR K x (0 + j) = p; lib_ring
    rw [e, K.one_mul] at m; exact m
  have g : O.le (sumR K (fun j => pwR K x (0 + j)) L) (K.add K.one K.one) :=
    ExpProdTail.geo_sum_le K O (fun j => pwR K x j) 0 ht hr L
  exact O.le_trans _ _ _ s g

/-- **SU(2) small activity from the general cone bound**: levels m + j, d = j + 1, 0 ≤ a_j ≤ A (j+1) y^{m+j},
    |χ_j| ≤ j + 1, 8y ≤ 1, A ≥ 0 ⇒ |Σ_{j<L} a_j χ_j| ≤ A y^m · 2 -/
theorem act_su2 (h1 : O.le K.zero K.one) (A y : R) (hA : O.le K.zero A) (hy0 : O.le K.zero y)
    (hx : O.le (K.add (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) y)
      (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) y)) K.one) (m : Nat) (a χ : Nat → R)
    (ha0 : ∀ j, O.le K.zero (a j)) (ha : ∀ j, O.le (a j) (K.mul (K.mul A (cN K (j + 1))) (pwR K y (m + j))))
    (hχ : ∀ j, O.le (K.neg (cN K (j + 1))) (χ j) ∧ O.le (χ j) (cN K (j + 1))) (L : Nat) :
    O.le (K.neg (K.mul A (K.mul (pwR K y m) (K.add K.one K.one)))) (sumR K (fun j => K.mul (a j) (χ j)) L) ∧
      O.le (sumR K (fun j => K.mul (a j) (χ j)) L) (K.mul A (K.mul (pwR K y m) (K.add K.one K.one))) := by
  obtain ⟨l, u⟩ := ConeGapG.cone_tail K O A y m (fun j => j) (fun j => cN K (j + 1)) a χ
    (fun j => SU2CharExp.cN_nn K O h1 (j + 1)) ha0 ha hχ L
  have dsum := dim_sum K O h1 y hy0 hx L
  have b := O.mul_le_mul_right _ _ _ dsum (AreaLower.pw_nn K O y hy0 h1 m)
  rw [K.mul_comm _ (pwR K y m), K.mul_comm _ (pwR K y m)] at b
  have c := O.mul_le_mul_right _ _ _ b hA
  rw [K.mul_comm _ A, K.mul_comm _ A] at c
  exact ⟨O.le_trans _ _ _ (ConeGap.neg_le K O _ _ c) l, O.le_trans _ _ _ u c⟩

end DimSU2

#print axioms DimSU2.term_le
#print axioms DimSU2.dim_sum
#print axioms DimSU2.act_su2
