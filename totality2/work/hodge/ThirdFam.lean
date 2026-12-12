/-
  hodge/ThirdFam.lean — T41 cycle 751 (goal G464): for m = 3k and 0 < a < k the four-term character
  [a, a + k, a + 2k, 3k − 3a] is balanced (computation: every m = 3k < 60, every admissible a; the μ₃-orbit
  analogue of the Triple family and of Shioda's standard (a, a + m/2, −2a, m/2)).

  Lean 4 core plus hodge/Triple (le_dest), hodge/PairBal (not_dv), hodge/InductiveStep (pair_m), hodge/UnitMul
  (gcd_dvd), hodge/APPair1 (dvd_gcd), hodge/GcdHand (div_mod, sub_add'), hodge/ModHand, hodge/TwistBal, lib/Semi.
    three_sum   j < 3, e ∈ {1, 2}:  j%3 + (j+e)%3 + (j+2e)%3 = 3
    unit3       gcd t (3k) = 1 ⇒ t = 3s + e, e ∈ {1, 2}
    red3        ⟨u + k·i⟩_{3k} = u + k·(i % 3)   (u < k)
    third_bal   the statement
-/
import hodge.Triple

namespace ThirdFam
open FTAChain Indecomp HalfGeneral GcdHand ModHand TwistBal PairBal UnitMul Triple

theorem lt3' (j : Nat) : j < 3 ∨ 3 ≤ j := Nat.lt_or_ge j 3

theorem lt3 : ∀ j : Nat, j < 3 → j = 0 ∨ j = 1 ∨ j = 2
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | j + 3, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero j)

theorem three_sum (j e : Nat) (hj : j < 3) (he : e = 1 ∨ e = 2) : j % 3 + (j + e) % 3 + (j + e + e) % 3 = 3 := by
  cases he with
  | inl h1 =>
    rw [h1]
    cases lt3 j hj with
    | inl a => rw [a]
    | inr b => cases b with
      | inl a => rw [a]
      | inr a => rw [a]
  | inr h2 =>
    rw [h2]
    cases lt3 j hj with
    | inl a => rw [a]
    | inr b => cases b with
      | inl a => rw [a]
      | inr a => rw [a]

theorem unit3 (t k : Nat) (hg : Nat.gcd t (k + k + k) = 1) : ∃ s e, t = 3 * s + e ∧ (e = 1 ∨ e = 2) := by
  have ⟨q, hq⟩ := div_mod 3 (Nat.succ_pos 2) (t + 1) t (Nat.lt_succ_self t)
  have hl : t % 3 < 3 := Nat.mod_lt _ (Nat.succ_pos 2)
  generalize t % 3 = e at hq hl
  refine ⟨q, e, by rw [hq]; lib_nat, ?_⟩
  cases lt3 e hl with
  | inl a =>
    exfalso
    rw [a] at hq
    have ⟨c, hc⟩ := APPair1.dvd_gcd 3 t (k + k + k) ⟨q, by rw [hq]; lib_nat⟩ ⟨k, by lib_nat⟩
    rw [hg] at hc
    exact absurd (one_of_dvd_one 3 c hc) (fun h => Nat.noConfusion (Nat.succ.inj h))
  | inr b => exact b

theorem red3 (k u : Nat) (hu : u < k) (i : Nat) : (u + k * i) % (k + k + k) = u + k * (i % 3) := by
  have hk : 0 < k + k + k := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le u) hu) (Nat.le_add_left k (k + k))
  have ⟨q, hq⟩ := div_mod 3 (Nat.succ_pos 2) (i + 1) i (Nat.lt_succ_self i)
  have hl : i % 3 < 3 := Nat.mod_lt _ (Nat.succ_pos 2)
  generalize i % 3 = j at hq hl ⊢
  have e : u + k * i = (u + k * j) + q * (k + k + k) := by rw [hq]; lib_nat
  rw [e, add_mul_mod' _ _ hk]
  apply mod_lt'
  have : u + k * j < k + k * j := Nat.add_lt_add_right hu _
  apply Nat.lt_of_lt_of_le this
  cases lt3 j hl with
  | inl a => rw [a, Nat.mul_zero, Nat.add_zero]; exact Nat.le_trans (Nat.le_add_right k k) (Nat.le_add_right _ k)
  | inr b => cases b with
    | inl a => rw [a, Nat.mul_one]; exact Nat.le_add_right _ k
    | inr a => rw [a, show k * 2 = k + k by lib_nat, ← Nat.add_assoc]; exact Nat.le_refl _

theorem third_bal (k a : Nat) (ha0 : 0 < a) (hak : a < k) :
    bal (k + k + k) [a, a + k, a + k + k, (k + k + k) - (a + a + a)] = true := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le a) hak
  have hM : 0 < k + k + k := Nat.lt_of_lt_of_le hk0 (Nat.le_add_left k (k + k))
  have h3a : a + a + a ≤ k + k + k := Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt hak) (Nat.le_of_lt hak)) (Nat.le_of_lt hak)
  generalize hz : (k + k + k) - (a + a + a) = z
  have hza : z + (a + a + a) = k + k + k := by rw [← hz]; exact sub_add' _ _ h3a
  have hz0 : 0 < z := by
    cases z with
    | zero =>
      rw [Nat.zero_add] at hza
      exact absurd hza (Nat.ne_of_lt (Nat.add_lt_add (Nat.add_lt_add hak hak) hak))
    | succ z => exact Nat.succ_pos z
  have hzm : z < k + k + k := by
    rw [← hza]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le ha0 (Nat.le_add_left a (a + a)))
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t _ hp
  have hg : Nat.gcd t (k + k + k) = 1 := Nat.eq_of_beq_eq_true hp
  have ⟨s, e, hs, he⟩ := unit3 t k hg
  have ⟨q, hq⟩ := div_mod (k + k + k) hM (t * a + 1) (t * a) (Nat.lt_succ_self _)
  have hrm : (t * a) % (k + k + k) < k + k + k := Nat.mod_lt _ hM
  generalize (t * a) % (k + k + k) = r at hq hrm
  have ⟨j, hj⟩ := div_mod k hk0 (r + 1) r (Nat.lt_succ_self _)
  have hu : r % k < k := Nat.mod_lt _ hk0
  generalize r % k = u at hj hu
  have hj3 : j < 3 := by
    cases lt3' j with
    | inl l => exact l
    | inr g =>
      exfalso
      have : k * 3 ≤ k * j := Nat.mul_le_mul_left k g
      have : k + k + k ≤ r := by
        rw [hj, show k + k + k = k * 3 by lib_nat]
        exact Nat.le_trans this (Nat.le_add_left _ _)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hrm this)
  -- the three shifted residues
  have m0 : (t * a) % (k + k + k) = u + k * (j % 3) := by
    rw [show t * a = (u + k * j) + q * (k + k + k) by rw [hq, hj]; lib_nat, add_mul_mod' _ _ hM, red3 k u hu j]
  have m1 : (t * (a + k)) % (k + k + k) = u + k * ((j + e) % 3) := by
    rw [show t * (a + k) = (u + k * (j + e)) + (q + s) * (k + k + k) by
      rw [show t * (a + k) = t * a + t * k by lib_nat, hq, hj, hs]; lib_nat, add_mul_mod' _ _ hM, red3 k u hu]
  have m2 : (t * (a + k + k)) % (k + k + k) = u + k * ((j + e + e) % 3) := by
    rw [show t * (a + k + k) = (u + k * (j + e + e)) + (q + s + s) * (k + k + k) by
      rw [show t * (a + k + k) = t * a + t * k + t * k by lib_nat, hq, hj, hs]; lib_nat, add_mul_mod' _ _ hM, red3 k u hu]
  have m3 : (t * (a + a + a)) % (k + k + k) = u + u + u := by
    rw [show t * (a + a + a) = (u + u + u) + (q + q + q + j) * (k + k + k) by
      rw [show t * (a + a + a) = t * a + t * a + t * a by lib_nat, hq, hj]; lib_nat, add_mul_mod' _ _ hM]
    exact mod_lt' _ _ (Nat.add_lt_add (Nat.add_lt_add hu hu) hu)
  have hm' : ∃ m', k + k + k = m' + 1 := by
    cases k with
    | zero => exact absurd hk0 (Nat.lt_irrefl 0)
    | succ k0 => exact ⟨k0 + 1 + (k0 + 1) + k0, rfl⟩
  have ⟨m', hm'e⟩ := hm'
  have pm : (t * z) % (k + k + k) + (t * (a + a + a)) % (k + k + k) = k + k + k := by
    rw [hm'e] at hza hzm hg ⊢
    exact InductiveStep.pair_m m' t z (a + a + a) hza (not_dv m' t z hg hz0 hzm)
  rw [m3] at pm
  show Nat.beq ((t * a) % (k + k + k) + ((t * (a + k)) % (k + k + k) + ((t * (a + k + k)) % (k + k + k)
      + ((t * z) % (k + k + k) + 0)))
      + ((t * a) % (k + k + k) + ((t * (a + k)) % (k + k + k) + ((t * (a + k + k)) % (k + k + k)
      + ((t * z) % (k + k + k) + 0))))) (4 * (k + k + k)) = true
  rw [m0, m1, m2]
  generalize (t * z) % (k + k + k) = w at pm ⊢
  have ts := three_sum j e hj3 he
  have x : u + k * (j % 3) + (u + k * ((j + e) % 3) + (u + k * ((j + e + e) % 3) + (w + 0)))
      = (w + (u + u + u)) + k * (j % 3 + (j + e) % 3 + (j + e + e) % 3) := by lib_nat
  rw [x, pm, ts]
  have y : k + k + k + k * 3 + (k + k + k + k * 3) = 4 * (k + k + k) := by lib_nat
  rw [y]; exact beq_self _

end ThirdFam

#print axioms ThirdFam.lt3
#print axioms ThirdFam.three_sum
#print axioms ThirdFam.unit3
#print axioms ThirdFam.lt3'
#print axioms ThirdFam.red3
#print axioms ThirdFam.third_bal
