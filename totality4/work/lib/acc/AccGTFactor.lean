/-
  lib/acc/AccGTFactor.lean — T46 shared library, P vs NP cell 5' (round 1622): the m-factor of a symmetric function
  (Grolmusz–Tardos, SIAM J. Comput. 29 (2000), Definition 3.3 and the proof of Theorem 3.7, p. 1214–1215). If the
  variables 0, …, n−1 are sent to classes cls i < C, the weight of x = z ∘ cls is Σ_c |class c| · z_c (weight_factor,
  double counting); when every class has exactly m members it is m · (weight of z) (weight_uniform). So the m-factor of
  a symmetric F(weight x) is the symmetric F(m · weight z) on C = p^j classes, and if it is a mod-p sum of functions
  each missing a class coordinate then F 0 ≡ F (m · p^j) (mod p) (factor_psimple, by AccNotPSimple.not_psimple).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTGlue

namespace LibAccGTFactor
open LibMod LibAccPSimple LibAccPSimSym LibAccNotPSimple LibAccGTClust LibAccGTPigeon LibAccGTGlue

theorem indw_lo (x : Nat) (w : Nat → Nat) : ∀ C, C ≤ x → sumV (fun c => ind x c * w c) C = 0
  | 0, _ => rfl
  | C + 1, h => by
    show sumV (fun c => ind x c * w c) C + ind x C * w C = 0
    rw [indw_lo x w C (Nat.le_of_succ_le h), ind_ne (Nat.ne_of_gt h), Nat.zero_mul]

theorem indw_hi (x : Nat) (w : Nat → Nat) : ∀ j, sumV (fun c => ind x c * w c) (x + 1 + j) = w x
  | 0 => by
    show sumV (fun c => ind x c * w c) x + ind x x * w x = w x
    rw [indw_lo x w x (Nat.le_refl x), ind_self, Nat.one_mul, Nat.zero_add]
  | j + 1 => by
    show sumV (fun c => ind x c * w c) (x + 1 + j) + ind x (x + 1 + j) * w (x + 1 + j) = w x
    have hne : x ≠ x + 1 + j := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_add_right _ _))
    rw [indw_hi x w j, ind_ne hne, Nat.zero_mul]
    rfl

/-- picking out one class from a weighted sum. -/
theorem indw (x C : Nat) (w : Nat → Nat) (h : x < C) : sumV (fun c => ind x c * w c) C = w x := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  have e : x + 1 + j = C := hj
  rw [← e]
  exact indw_hi x w j

theorem clN_ind (cls : Nat → Nat) (c n : Nat) : clN cls c (n + 1) = clN cls c n + ind (cls n) c := rfl

/-- **double counting: the weight of z ∘ cls is Σ_c |class c| · z_c.** -/
theorem weight_factor (cls : Nat → Nat) (C : Nat) (z : Nat → Bool) : ∀ n, (∀ i, i < n → cls i < C) →
    linF (fun _ => 1) (fun i => z (cls i)) n = sumV (fun c => clN cls c n * bv (z c)) C
  | 0, _ => by
    show 0 = sumV (fun c => 0 * bv (z c)) C
    exact (zero_sum C).symm
  | n + 1, h => by
    show linF (fun _ => 1) (fun i => z (cls i)) n + 1 * bv (z (cls n)) =
      sumV (fun c => (clN cls c n + ind (cls n) c) * bv (z c)) C
    rw [weight_factor cls C z n (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rw [sum_congr C (fun c => (clN cls c n + ind (cls n) c) * bv (z c))
      (fun c => clN cls c n * bv (z c) + ind (cls n) c * bv (z c)) (fun c => by
        generalize clN cls c n = A; generalize ind (cls n) c = B; generalize bv (z c) = D; lib_nat)]
    rw [sumV_add (fun c => clN cls c n * bv (z c)) (fun c => ind (cls n) c * bv (z c)) C,
      indw (cls n) C (fun c => bv (z c)) (h n (Nat.lt_succ_self n)), Nat.one_mul]
where
  zero_sum : ∀ C, sumV (fun c => 0 * bv (z c)) C = 0
    | 0 => rfl
    | C + 1 => by
      show sumV (fun c => 0 * bv (z c)) C + 0 * bv (z C) = 0
      rw [zero_sum C, Nat.zero_mul]
  sum_congr : ∀ (C : Nat) (f g : Nat → Nat), (∀ c, f c = g c) → sumV f C = sumV g C
    | 0, _, _, _ => rfl
    | C + 1, f, g, hfg => by
      show sumV f C + f C = sumV g C + g C
      rw [sum_congr C f g hfg, hfg C]

theorem sum_congr_lt : ∀ (C : Nat) (f g : Nat → Nat), (∀ c, c < C → f c = g c) → sumV f C = sumV g C
  | 0, _, _, _ => rfl
  | C + 1, f, g, hfg => by
    show sumV f C + f C = sumV g C + g C
    rw [sum_congr_lt C f g (fun c hc => hfg c (Nat.lt_succ_of_lt hc)), hfg C (Nat.lt_succ_self C)]

theorem sum_mul_l (m : Nat) (f : Nat → Nat) : ∀ C, sumV (fun c => m * f c) C = m * sumV f C
  | 0 => rfl
  | C + 1 => by
    show sumV (fun c => m * f c) C + m * f C = m * (sumV f C + f C)
    rw [sum_mul_l m f C]
    generalize sumV f C = A; generalize f C = B; lib_nat

/-- **every class of size m: the weight of z ∘ cls is m · (weight of z).** -/
theorem weight_uniform (cls : Nat → Nat) (C m : Nat) (z : Nat → Bool) (n : Nat) (hc : ∀ i, i < n → cls i < C)
    (hm : ∀ c, c < C → clN cls c n = m) :
    linF (fun _ => 1) (fun i => z (cls i)) n = m * sumV (fun c => bv (z c)) C := by
  rw [weight_factor cls C z n hc, ← sum_mul_l m (fun c => bv (z c)) C]
  exact sum_congr_lt C _ _ (fun c h => by show clN cls c n * bv (z c) = m * bv (z c); rw [hm c h])

/-- **the m-factor of a symmetric function: if F(m · weight y) on p^j class coordinates is a mod-p sum of functions
  each missing a coordinate, then F 0 ≡ F (m · p^j) (mod p).** -/
theorem factor_psimple (k : Nat) (hp : LibZp.Prime1 k) (j m S : Nat) (G : Nat → List Bool → Int) (I : Nat → Nat)
    (hG : ∀ i, i < S → I i < (k + 1) ^ j ∧ Indep (I i) (G i)) (F : Nat → Int) (kk : List Bool → Int)
    (hf : ∀ y, F (m * wt y) = sumF G S y + ((k + 1 : Nat) : Int) * kk y) :
    ∃ K : Int, F 0 - F (m * (k + 1) ^ j) = ((k + 1 : Nat) : Int) * K := by
  obtain ⟨K, hK⟩ := not_psimple k hp j S G I hG (fun w => F (m * w)) kk hf
  refine ⟨K, ?_⟩
  have e : F (m * 0) = F 0 := by rw [Nat.mul_zero]
  rw [← e]
  exact hK

end LibAccGTFactor

#print axioms LibAccGTFactor.indw_lo
#print axioms LibAccGTFactor.indw_hi
#print axioms LibAccGTFactor.indw
#print axioms LibAccGTFactor.clN_ind
#print axioms LibAccGTFactor.weight_factor
#print axioms LibAccGTFactor.sum_congr_lt
#print axioms LibAccGTFactor.sum_mul_l
#print axioms LibAccGTFactor.weight_uniform
#print axioms LibAccGTFactor.factor_psimple
