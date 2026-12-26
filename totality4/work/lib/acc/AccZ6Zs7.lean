import lib.Semi
/-
  lib/acc/AccZ6Zs7.lean — T46 shared library, P vs NP cell 5' (round 653). **Zero-sums in Z_6 of the wrong size.**
  Every multiset of 7 residues mod 6 has a nonempty sub-multiset with sum 0 mod 6 whose size is not 0 mod 4
  (zs7; finite check allBad_true by decide, over the residue counts c_0, ..., c_5 with c_0 + ... + c_5 = 7). This is
  the arithmetic core of round 652: ten inputs no two of which share a bottom gate stop a MOD_6 top gate from
  computing the second count bit.
  Lean 4 core only, proofs by hand and by decide, no axioms.
-/
namespace LibAccZ6Zs7
set_option autoImplicit false

def anyR : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || anyR n p

def allR : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allR n p

theorem anyR_spec : ∀ (n : Nat) (p : Nat → Bool), anyR n p = true → ∃ i, i < n ∧ p i = true
  | 0, _, h => Bool.noConfusion h
  | n + 1, p, h => by
    cases hp : p n with
    | true => exact ⟨n, Nat.lt_succ_self n, hp⟩
    | false =>
      have h2 : anyR n p = true := by
        have e : anyR (n + 1) p = (p n || anyR n p) := rfl
        rw [e, hp] at h; exact h
      obtain ⟨i, hi, he⟩ := anyR_spec n p h2
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

theorem allR_spec : ∀ (n : Nat) (p : Nat → Bool), allR n p = true → ∀ i, i < n → p i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, p, h, i, hi => by
    have e : allR (n + 1) p = (p n && allR n p) := rfl
    cases hp : p n with
    | false => rw [e, hp] at h; exact Bool.noConfusion h
    | true =>
      rw [e, hp] at h
      cases Nat.lt_or_ge i n with
      | inl hl => exact allR_spec n p h i hl
      | inr hge =>
        have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
        rw [this]; exact hp

/-- Some choice k_i ≤ c_i with sum 0 mod 6 and size not 0 mod 4 (size 0 has size 0 mod 4, so it is excluded). -/
def bad (c0 c1 c2 c3 c4 c5 : Nat) : Bool :=
  anyR (c0+1) fun k0 => anyR (c1+1) fun k1 => anyR (c2+1) fun k2 => anyR (c3+1) fun k3 =>
  anyR (c4+1) fun k4 => anyR (c5+1) fun k5 =>
    (k1 + 2*k2 + 3*k3 + 4*k4 + 5*k5) % 6 == 0 && (k0+k1+k2+k3+k4+k5) % 4 != 0

def allBad : Bool :=
  allR 8 fun c0 => allR 8 fun c1 => allR 8 fun c2 => allR 8 fun c3 => allR 8 fun c4 =>
    !(Nat.ble (c0+c1+c2+c3+c4) 7) || bad c0 c1 c2 c3 c4 (7 - (c0+c1+c2+c3+c4))

theorem allBad_true : allBad = true := by decide

theorem add_sub_l : ∀ (n m : Nat), n + m - n = m
  | 0, m => by rw [Nat.zero_add]; rfl
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat, Nat.succ_sub_succ]
    exact add_sub_l n m

theorem le_sum (a b : Nat) (h : a + b = 7) : a < 8 := by
  have := Nat.lt_succ_of_le (Nat.le_add_right a b)
  rw [h] at this; exact this

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem ne4 (a : Nat) (h : (a % 4 != 0) = true) : a % 4 ≠ 0 := fun e => by rw [e] at h; exact Bool.noConfusion h

/-- **Seven residues mod 6 always contain a zero-sum sub-multiset whose size is not divisible by 4.** -/
theorem zs7 (c0 c1 c2 c3 c4 c5 : Nat) (h : c0 + c1 + c2 + c3 + c4 + c5 = 7) :
    ∃ k0 k1 k2 k3 k4 k5, k0 ≤ c0 ∧ k1 ≤ c1 ∧ k2 ≤ c2 ∧ k3 ≤ c3 ∧ k4 ≤ c4 ∧ k5 ≤ c5 ∧
      (k1 + 2*k2 + 3*k3 + 4*k4 + 5*k5) % 6 = 0 ∧ (k0+k1+k2+k3+k4+k5) % 4 ≠ 0 := by
  have hA := allBad_true
  have h0 : c0 < 8 := le_sum c0 (c1 + c2 + c3 + c4 + c5) (by rw [← h]; lib_nat)
  have h1 : c1 < 8 := le_sum c1 (c0 + c2 + c3 + c4 + c5) (by rw [← h]; lib_nat)
  have h2 : c2 < 8 := le_sum c2 (c0 + c1 + c3 + c4 + c5) (by rw [← h]; lib_nat)
  have h3 : c3 < 8 := le_sum c3 (c0 + c1 + c2 + c4 + c5) (by rw [← h]; lib_nat)
  have h4 : c4 < 8 := le_sum c4 (c0 + c1 + c2 + c3 + c5) (by rw [← h]; lib_nat)
  have q := allR_spec _ _ (allR_spec _ _ (allR_spec _ _ (allR_spec _ _ (allR_spec _ _ hA c0 h0) c1 h1) c2 h2) c3 h3) c4 h4
  have hS : c0+c1+c2+c3+c4 + c5 = 7 := h
  have hle : Nat.ble (c0+c1+c2+c3+c4) 7 = true := by
    apply Nat.ble_eq_true_of_le; rw [← hS]; exact Nat.le_add_right _ _
  have h5 : 7 - (c0+c1+c2+c3+c4) = c5 := by
    rw [← hS]; exact add_sub_l _ _
  have qb : bad c0 c1 c2 c3 c4 c5 = true := by
    have e : (!(Nat.ble (c0+c1+c2+c3+c4) 7) || bad c0 c1 c2 c3 c4 (7 - (c0+c1+c2+c3+c4))) = true := q
    rw [hle, h5] at e; exact e
  obtain ⟨k0, hk0, r0⟩ := anyR_spec _ _ qb
  obtain ⟨k1, hk1, r1⟩ := anyR_spec _ _ r0
  obtain ⟨k2, hk2, r2⟩ := anyR_spec _ _ r1
  obtain ⟨k3, hk3, r3⟩ := anyR_spec _ _ r2
  obtain ⟨k4, hk4, r4⟩ := anyR_spec _ _ r3
  obtain ⟨k5, hk5, r5⟩ := anyR_spec _ _ r4
  exact ⟨k0, k1, k2, k3, k4, k5, Nat.le_of_lt_succ hk0, Nat.le_of_lt_succ hk1, Nat.le_of_lt_succ hk2,
    Nat.le_of_lt_succ hk3, Nat.le_of_lt_succ hk4, Nat.le_of_lt_succ hk5,
    Nat.eq_of_beq_eq_true (and_l _ _ r5), ne4 _ (and_r _ _ r5)⟩

end LibAccZ6Zs7

#print axioms LibAccZ6Zs7.anyR
#print axioms LibAccZ6Zs7.allR
#print axioms LibAccZ6Zs7.anyR_spec
#print axioms LibAccZ6Zs7.allR_spec
#print axioms LibAccZ6Zs7.bad
#print axioms LibAccZ6Zs7.allBad
#print axioms LibAccZ6Zs7.allBad_true
#print axioms LibAccZ6Zs7.add_sub_l
#print axioms LibAccZ6Zs7.le_sum
#print axioms LibAccZ6Zs7.and_l
#print axioms LibAccZ6Zs7.and_r
#print axioms LibAccZ6Zs7.ne4
#print axioms LibAccZ6Zs7.zs7
