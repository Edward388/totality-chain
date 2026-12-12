/-
  ym/OField — T45, cycle 82 (Lad5 step 1): ordered fields, expectations and the volume step.

  OF: an ordered ring with inverses of nonzero elements (ℚ, ℝ, …), inverse positive on positives.
    E Z_X Z = Z_X · Z⁻¹                       expectation
    cov_bound      from −B Z² ≤ 2(Z_{pq} Z − Z_p Z_q) ≤ B Z²:  −B ≤ 2(⟨pq⟩ − ⟨p⟩⟨q⟩) ≤ B
    step_bound     if ⟨w⟩ ≥ m > 0 and |⟨Ow⟩ − ⟨O⟩⟨w⟩| ≤ c, then |⟨Ow⟩/⟨w⟩ − ⟨O⟩| ≤ c κ  (κ m = 1)
  Adding a plaquette y to a volume multiplies the integrand by its weight w_y: ⟨O⟩_{Λ+y} = ⟨O w_y⟩_Λ / ⟨w_y⟩_Λ, so the
  change of an expectation under adding a plaquette is a covariance divided by ⟨w_y⟩ ≥ m — bounded by the clustering
  theorem when y is far from O.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GapZd

namespace OField

open YMChain Signed

variable {R : Type} (K : DetChain.CRing R)

structure OF (O : ORing K) where
  inv : R → R
  mul_inv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one
  inv_pos : ∀ a, O.le K.zero a → a ≠ K.zero → O.le K.zero (inv a)

variable (O : ORing K) (F : OF K O)

def E (zx z : R) : R := K.mul zx (F.inv z)

theorem inv_ne (a : R) (ha : a ≠ K.zero) (h10 : K.one ≠ K.zero) : F.inv a ≠ K.zero := fun h => by
  have := F.mul_inv a ha; rw [h, DetChain.mul_zero] at this; exact h10 this.symm

/-- Divide a two-sided bound by a positive element. -/
theorem div_bnd (x c z : R) (hz0 : O.le K.zero z) (hz : z ≠ K.zero) (h10 : K.one ≠ K.zero)
    (h : O.le (K.neg (K.mul c z)) x ∧ O.le x (K.mul c z)) :
    O.le (K.neg c) (K.mul x (F.inv z)) ∧ O.le (K.mul x (F.inv z)) c := by
  have hi := F.inv_pos z hz0 hz
  have e : K.mul (K.mul c z) (F.inv z) = c := by rw [K.mul_assoc, F.mul_inv z hz, K.mul_comm, K.one_mul]
  have a := O.mul_le_mul_right _ _ _ h.1 hi
  have b := O.mul_le_mul_right _ _ _ h.2 hi
  rw [neg_mul', e] at a
  rw [e] at b
  exact ⟨a, b⟩

/-- **Covariance bound in ratio form.** -/
theorem cov_bound (zpq zp zq z B : R) (hz0 : O.le K.zero z) (hz : z ≠ K.zero) (h10 : K.one ≠ K.zero)
    (h : O.le (K.neg (K.mul B (K.mul z z))) (K.add (K.add (K.mul zpq z) (K.neg (K.mul zp zq)))
          (K.add (K.mul zpq z) (K.neg (K.mul zp zq)))) ∧
         O.le (K.add (K.add (K.mul zpq z) (K.neg (K.mul zp zq))) (K.add (K.mul zpq z) (K.neg (K.mul zp zq))))
          (K.mul B (K.mul z z))) :
    let c := K.add (E K O F zpq z) (K.neg (K.mul (E K O F zp z) (E K O F zq z)))
    O.le (K.neg B) (K.add c c) ∧ O.le (K.add c c) B := by
  intro c
  have hzz0 : O.le K.zero (K.mul z z) := O.mul_nonneg _ _ hz0 hz0
  have hzz : K.mul z z ≠ K.zero := fun e => hz (O.pos_mul_eq_zero z z hz0 hz e)
  have d := div_bnd K O F _ B (K.mul z z) hzz0 hzz h10 h
  -- (D + D)/(z z) = c + c
  have ei : F.inv (K.mul z z) = K.mul (F.inv z) (F.inv z) := by
    have u : K.mul (K.mul z z) (K.mul (F.inv z) (F.inv z)) = K.one := by
      rw [K.mul_assoc, ← K.mul_assoc z (F.inv z), F.mul_inv z hz, K.one_mul, F.mul_inv z hz]
    have v := F.mul_inv (K.mul z z) hzz
    -- uniqueness of inverses
    calc F.inv (K.mul z z) = K.mul (F.inv (K.mul z z)) K.one :=
          (show K.mul (F.inv (K.mul z z)) K.one = F.inv (K.mul z z) by rw [K.mul_comm]; exact K.one_mul _).symm
      _ = K.mul (F.inv (K.mul z z)) (K.mul (K.mul z z) (K.mul (F.inv z) (F.inv z))) := by rw [u]
      _ = K.mul (K.mul (K.mul z z) (F.inv (K.mul z z))) (K.mul (F.inv z) (F.inv z)) := by
          rw [← K.mul_assoc, K.mul_comm (F.inv (K.mul z z))]
      _ = _ := by rw [v, K.one_mul]
  have ec : K.mul (K.add (K.add (K.mul zpq z) (K.neg (K.mul zp zq))) (K.add (K.mul zpq z) (K.neg (K.mul zp zq))))
      (F.inv (K.mul z z)) = K.add c c := by
    have one : K.mul (K.add (K.mul zpq z) (K.neg (K.mul zp zq))) (K.mul (F.inv z) (F.inv z)) = c := by
      show _ = K.add (K.mul zpq (F.inv z)) (K.neg (K.mul (K.mul zp (F.inv z)) (K.mul zq (F.inv z))))
      rw [DetChain.right_distrib, neg_mul']
      congr 1
      · rw [← K.mul_assoc, K.mul_assoc zpq z, F.mul_inv z hz, K.mul_comm zpq K.one, K.one_mul]
      · congr 1
        rw [K.mul_assoc, ← K.mul_assoc zq (F.inv z) (F.inv z), K.mul_comm zq (F.inv z), K.mul_assoc (F.inv z),
          ← K.mul_assoc zp, K.mul_comm (F.inv z) zq]
    rw [ei, DetChain.right_distrib, one]
  rw [ec] at d
  exact d

/-- **One volume step.** -/
theorem step_bound (eow eo ew c m κ : R) (h10 : K.one ≠ K.zero) (hm : O.le K.zero m) (hmne : m ≠ K.zero)
    (hκm : K.mul κ m = K.one) (hκ : O.le K.zero κ) (hw : O.le m ew)
    (hc : O.le (K.neg c) (K.add eow (K.neg (K.mul eo ew))) ∧ O.le (K.add eow (K.neg (K.mul eo ew))) c)
    (hc0 : O.le K.zero c) :
    O.le (K.neg (K.mul c κ)) (K.add (K.mul eow (F.inv ew)) (K.neg eo)) ∧
      O.le (K.add (K.mul eow (F.inv ew)) (K.neg eo)) (K.mul c κ) := by
  have hew0 : O.le K.zero ew := O.le_trans _ _ _ hm hw
  have hewne : ew ≠ K.zero := fun e => by
    rw [e] at hw; exact hmne (O.le_antisymm _ _ hw hm)
  have hi := F.inv_pos ew hew0 hewne
  -- eow/ew − eo = (eow − eo ew)/ew
  have e : K.add (K.mul eow (F.inv ew)) (K.neg eo) = K.mul (K.add eow (K.neg (K.mul eo ew))) (F.inv ew) := by
    rw [DetChain.right_distrib, neg_mul', K.mul_assoc, F.mul_inv ew hewne, K.mul_comm eo K.one, K.one_mul]
  rw [e]
  -- 1/ew ≤ κ
  have hiκ : O.le (F.inv ew) κ := by
    have a := O.mul_le_mul_right m ew (K.mul κ (F.inv ew)) hw (O.mul_nonneg _ _ hκ hi)
    have e1 : K.mul m (K.mul κ (F.inv ew)) = F.inv ew := by rw [← K.mul_assoc, K.mul_comm m κ, hκm, K.one_mul]
    have e2 : K.mul ew (K.mul κ (F.inv ew)) = κ := by
      rw [K.mul_comm κ, ← K.mul_assoc, F.mul_inv ew hewne, K.one_mul]
    rw [e1, e2] at a; exact a
  have b := bnd_mul K O _ _ _ _ hc0 hi hc ⟨O.le_trans _ _ _ (by
      have := neg_le_neg K O _ _ hi
      have e0 : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      rw [e0] at this; exact this) hi, O.le_refl _⟩
  have cκ : O.le (K.mul c (F.inv ew)) (K.mul c κ) := by
    rw [K.mul_comm c, K.mul_comm c]; exact O.mul_le_mul_right _ _ _ hiκ hc0
  exact ⟨O.le_trans _ _ _ (neg_le_neg K O _ _ cκ) b.1, O.le_trans _ _ _ b.2 cκ⟩

end OField

#print axioms OField.div_bnd
#print axioms OField.cov_bound
#print axioms OField.step_bound
