/-
  ym/FusionCone2 — T45C-CL1-G-b step 1′: the bond-moving cone bound that keeps the exponent.  On the abstract
  fusion data of ym/FusionCone, with the two-sided level rule
      N_{ijk} ≠ 0  ⇒  l_k ≤ l_i + l_j  and  l_j ≤ l_i + l_k
  (for SU(2): |j − k| ≤ i ≤ j + k), weights in the cone 0 ≤ b_i ≤ A y^{2 l_i}, 0 ≤ b'_i ≤ A' y^{2 l_i} (0 ≤ y ≤ 1) give
      P_k ≤ A A' d_k y^{2 l_k} Σ_j d_j² h_{jk}  (the scales are carried, no normalisation),   h_{jk} = 1 if l_j ≤ l_k,  y^{4 |l_j − l_k|} otherwise,
  so the exponent 2 l_k is kept (ym/FusionCone lost half of it); the sum is a polynomial in l_k plus a geometric
  tail, to be bounded for each group.  |a − b| is CgSplit.dist (structural, no truncated subtraction).
    dist_le_add  k ≤ j ⇒ k + |j − k| = j
    hw           the weight h_{jk}
    term_le2     one term of P_k
    prod_cone2   the statement above
  Lean 4 core only, no axioms.
-/
import ym.FusionCone
import ym.HeatUpper

namespace FusionCone2

open YMChain LinkIntegral ExpProdE FusionCone

theorem dist_le_add : ∀ j k : Nat, k ≤ j → k + CgSplit.dist j k = j
  | 0, k, h => by
    cases k with
    | zero => rfl
    | succ k => exact absurd h (Nat.not_succ_le_zero k)
  | j + 1, 0, _ => Nat.zero_add (j + 1)
  | j + 1, k + 1, h =>
    (Nat.succ_add k (CgSplit.dist j k)).trans (congrArg Nat.succ (dist_le_add j k (Nat.le_of_succ_le_succ h)))

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)
variable {L : Nat} (Φ : Fus K O L)

/-- the weight h_{jk} -/
def hw (y : R) (j k : Nat) : R :=
  cond (Nat.ble (Φ.lev j) (Φ.lev k)) K.one
    (pwR K y (CgSplit.dist (Φ.lev j) (Φ.lev k) + CgSplit.dist (Φ.lev j) (Φ.lev k) +
      (CgSplit.dist (Φ.lev j) (Φ.lev k) + CgSplit.dist (Φ.lev j) (Φ.lev k))))

theorem hw_nn (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (j k : Nat) : O.le K.zero (hw K O Φ y j k) := by
  unfold hw
  cases Nat.ble (Φ.lev j) (Φ.lev k) with
  | true => exact h1
  | false => exact AreaLower.pw_nn K O y hy0 h1 _

theorem le_dest' {n m : Nat} (h : n ≤ m) : ∃ k, n + k = m := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem ble_false_le : ∀ a b : Nat, Nat.ble a b = false → b ≤ a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_le _
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_false_le a b h)

theorem le_cancel_r (a c : Nat) : ∀ b : Nat, a + b ≤ c + b → a ≤ c
  | 0, h => h
  | b + 1, h => le_cancel_r a c b (Nat.le_of_succ_le_succ h)

/-- the exponent bound behind one term -/
theorem pw_term (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (i j k : Nat)
    (hu : Φ.lev k ≤ Φ.lev i + Φ.lev j) (hl : Φ.lev j ≤ Φ.lev i + Φ.lev k) :
    O.le (pwR K y ((Φ.lev i + Φ.lev i) + (Φ.lev j + Φ.lev j)))
      (K.mul (pwR K y (Φ.lev k + Φ.lev k)) (hw K O Φ y j k)) := by
  unfold hw
  cases hb : Nat.ble (Φ.lev j) (Φ.lev k) with
  | true =>
    show O.le _ (K.mul _ K.one)
    rw [K.mul_comm, K.one_mul]
    obtain ⟨m, hm⟩ := le_dest' hu
    have ex : (Φ.lev i + Φ.lev i) + (Φ.lev j + Φ.lev j) = (Φ.lev k + Φ.lev k) + (m + m) := by
      have r : (Φ.lev k + Φ.lev k) + (m + m) = (Φ.lev k + m) + (Φ.lev k + m) := by lib_nat
      rw [r, hm]; lib_nat
    rw [ex]
    exact pw_anti K O h1 y hy0 hy1 _ _
  | false =>
    show O.le _ (K.mul _ (pwR K y _))
    have hlt : Φ.lev k ≤ Φ.lev j := ble_false_le _ _ hb
    have hd := dist_le_add (Φ.lev j) (Φ.lev k) hlt
    generalize CgSplit.dist (Φ.lev j) (Φ.lev k) = e at hd ⊢
    -- l_j = l_k + e and l_j ≤ l_i + l_k give e ≤ l_i
    have hei : e ≤ Φ.lev i := by
      rw [← hd, Nat.add_comm (Φ.lev k) e] at hl
      exact le_cancel_r e (Φ.lev i) (Φ.lev k) hl
    obtain ⟨f, hf⟩ := le_dest' hei
    rw [← GKS.pwR_add]
    have ex : (Φ.lev i + Φ.lev i) + (Φ.lev j + Φ.lev j) =
        (Φ.lev k + Φ.lev k + (e + e + (e + e))) + (f + f) := by
      rw [← hf, ← hd]; lib_nat
    rw [ex]
    exact pw_anti K O h1 y hy0 hy1 _ _

/-- one term of the product coefficient, exponent kept; the cone scales A, A' multiply -/
theorem term_le2 (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (A A' : R)
    (hA : O.le K.zero A) (hA' : O.le K.zero A') (b b' : Nat → R)
    (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (K.mul A (pwR K y (Φ.lev i + Φ.lev i))))
    (hb0' : ∀ i, O.le K.zero (b' i)) (hb' : ∀ i, O.le (b' i) (K.mul A' (pwR K y (Φ.lev i + Φ.lev i))))
    (hl2 : ∀ i j k, Φ.N i j k = K.zero ∨ (Φ.lev k ≤ Φ.lev i + Φ.lev j ∧ Φ.lev j ≤ Φ.lev i + Φ.lev k)) (i j k : Nat) :
    O.le (K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k)))
      (K.mul (K.mul A A') (K.mul (K.mul (K.mul (pwR K y (Φ.lev k + Φ.lev k)) (hw K O Φ y j k)) (Φ.d j))
        (K.mul (Φ.d i) (Φ.N i j k)))) := by
  have hD : O.le K.zero (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (Φ.d_nn i) (Φ.d_nn j)) (Φ.N_nn i j k)
  have e1 : K.mul (K.mul A A') (K.mul (K.mul (K.mul (pwR K y (Φ.lev k + Φ.lev k)) (hw K O Φ y j k)) (Φ.d j))
        (K.mul (Φ.d i) (Φ.N i j k))) =
      K.mul (K.mul (K.mul A A') (K.mul (pwR K y (Φ.lev k + Φ.lev k)) (hw K O Φ y j k)))
        (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k)) := by
    lib_ring
  rw [e1]
  cases hl2 i j k with
  | inl hz =>
    rw [hz]
    have z : ∀ u : R, K.mul u (K.mul (K.mul (Φ.d i) (Φ.d j)) K.zero) = K.zero := fun u => by lib_ring
    rw [z, z]; exact O.le_refl _
  | inr hl =>
    have pi := AreaLower.pw_nn K O y hy0 h1 (Φ.lev i + Φ.lev i)
    have p1 := O.mul_le_mul_right _ _ _ (hb i) (hb0' j)
    have p2 := O.mul_le_mul_right _ _ _ (hb' j) (O.mul_nonneg _ _ hA pi)
    rw [K.mul_comm (b' j)] at p2
    have p12 := O.le_trans _ _ _ p1 p2
    have e2 : K.mul (K.mul A' (pwR K y (Φ.lev j + Φ.lev j))) (K.mul A (pwR K y (Φ.lev i + Φ.lev i))) =
        K.mul (K.mul A A') (pwR K y ((Φ.lev i + Φ.lev i) + (Φ.lev j + Φ.lev j))) := by
      rw [GKS.pwR_add K y (Φ.lev i + Φ.lev i) (Φ.lev j + Φ.lev j)]; lib_ring
    rw [e2] at p12
    have q0 := pw_term K O Φ h1 y hy0 hy1 i j k hl.1 hl.2
    have q := O.le_trans _ _ _ p12 (ExpProdTail.mul_le_l K O _ (O.mul_nonneg _ _ hA hA') q0)
    exact O.mul_le_mul_right _ _ _ q hD

/-- **the product of two cone weights keeps the exponent** (scales A, A') -/
theorem prod_cone2 (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (A A' : R)
    (hA : O.le K.zero A) (hA' : O.le K.zero A') (b b' : Nat → R)
    (hb0 : ∀ i, O.le K.zero (b i)) (hb : ∀ i, O.le (b i) (K.mul A (pwR K y (Φ.lev i + Φ.lev i))))
    (hb0' : ∀ i, O.le K.zero (b' i)) (hb' : ∀ i, O.le (b' i) (K.mul A' (pwR K y (Φ.lev i + Φ.lev i))))
    (hl2 : ∀ i j k, Φ.N i j k = K.zero ∨ (Φ.lev k ≤ Φ.lev i + Φ.lev j ∧ Φ.lev j ≤ Φ.lev i + Φ.lev k)) (k : Nat) :
    O.le (sumR K (fun j => sumR K (fun i => K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k))) L) L)
      (K.mul (K.mul A A') (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k + Φ.lev k)))
        (sumR K (fun j => K.mul (K.mul (Φ.d j) (Φ.d j)) (hw K O Φ y j k)) L))) := by
  have AA := O.mul_nonneg _ _ hA hA'
  have inner : ∀ j, O.le (sumR K (fun i => K.mul (K.mul (b i) (b' j)) (K.mul (K.mul (Φ.d i) (Φ.d j)) (Φ.N i j k))) L)
      (K.mul (K.mul A A') (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k + Φ.lev k)))
        (K.mul (K.mul (Φ.d j) (Φ.d j)) (hw K O Φ y j k)))) := fun j => by
    have s0 := sumR_mono K O _ _ (fun i => term_le2 K O Φ h1 y hy0 hy1 A A' hA hA' b b' hb0 hb hb0' hb' hl2 i j k) L
    rw [sumR_smul, sumR_smul] at s0
    have ha : O.le K.zero (K.mul (K.mul (pwR K y (Φ.lev k + Φ.lev k)) (hw K O Φ y j k)) (Φ.d j)) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (AreaLower.pw_nn K O y hy0 h1 _) (hw_nn K O Φ h1 y hy0 j k)) (Φ.d_nn j)
    have dm := ExpProdTail.mul_le_l K O _ AA (ExpProdTail.mul_le_l K O _ ha (Φ.dim j k))
    have s := O.le_trans _ _ _ s0 dm
    have e : K.mul (K.mul A A') (K.mul (K.mul (K.mul (pwR K y (Φ.lev k + Φ.lev k)) (hw K O Φ y j k)) (Φ.d j))
          (K.mul (Φ.d k) (Φ.d j))) =
        K.mul (K.mul A A') (K.mul (K.mul (Φ.d k) (pwR K y (Φ.lev k + Φ.lev k)))
          (K.mul (K.mul (Φ.d j) (Φ.d j)) (hw K O Φ y j k))) := by
      lib_ring
    rw [e] at s; exact s
  have s := sumR_mono K O _ _ inner L
  rw [sumR_smul, sumR_smul] at s
  exact s

end FusionCone2

#print axioms FusionCone2.dist_le_add
#print axioms FusionCone2.hw_nn
#print axioms FusionCone2.le_dest'
#print axioms FusionCone2.ble_false_le
#print axioms FusionCone2.le_cancel_r
#print axioms FusionCone2.pw_term
#print axioms FusionCone2.term_le2
#print axioms FusionCone2.prod_cone2
