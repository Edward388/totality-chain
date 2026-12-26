import lib.acc.AccZ6Zs7
/-
  lib/acc/AccZ6Zs11.lean — T46 shared library, P vs NP cell 5' (round 668). **Zero-sums in Z_6 of size 2 mod 4.**
  Every multiset of 11 residues mod 6 has a sub-multiset with sum 0 mod 6 whose size is 2 mod 4 (zs11; finite check
  allBad2_true by decide over the residue counts, pruned by partial sums). Ten residues do not suffice
  ({4^5, 5^5}). This is the arithmetic core of the parity-advice form of round 652: eleven inputs no two of which
  share a bottom gate stop a MOD_6 top gate, even together with the parity of the count, from computing the second
  count bit.
  Lean 4 core only, proofs by hand and by decide, no axioms.
-/
namespace LibAccZ6Zs11
set_option autoImplicit false
open LibAccZ6Zs7 (anyR allR anyR_spec allR_spec add_sub_l and_l and_r)

def bad2 (c0 c1 c2 c3 c4 c5 : Nat) : Bool :=
  anyR (c0+1) fun k0 => anyR (c1+1) fun k1 => anyR (c2+1) fun k2 => anyR (c3+1) fun k3 =>
  anyR (c4+1) fun k4 => anyR (c5+1) fun k5 =>
    (k1 + 2*k2 + 3*k3 + 4*k4 + 5*k5) % 6 == 0 && (k0+k1+k2+k3+k4+k5) % 4 == 2

def allBad2 : Bool :=
  allR 12 fun c0 => allR 12 fun c1 => (!(Nat.ble (c0+c1) 11) ||
  allR 12 fun c2 => (!(Nat.ble (c0+c1+c2) 11) ||
  allR 12 fun c3 => (!(Nat.ble (c0+c1+c2+c3) 11) ||
  allR 12 fun c4 => (!(Nat.ble (c0+c1+c2+c3+c4) 11) || bad2 c0 c1 c2 c3 c4 (11 - (c0+c1+c2+c3+c4))))))

theorem allBad2_true : allBad2 = true := by decide

theorem le12 (a b : Nat) (h : a + b = 11) : a < 12 := by
  have := Nat.lt_succ_of_le (Nat.le_add_right a b)
  rw [h] at this; exact this

theorem guard (a b : Bool) (ha : a = true) (h : (!a || b) = true) : b = true := by
  rw [ha] at h; exact h

theorem ble11 (s t : Nat) (h : s + t = 11) : Nat.ble s 11 = true := by
  apply Nat.ble_eq_true_of_le; rw [← h]; exact Nat.le_add_right _ _

/-- **Eleven residues mod 6 always contain a zero-sum sub-multiset whose size is 2 mod 4.** -/
theorem zs11 (c0 c1 c2 c3 c4 c5 : Nat) (h : c0 + c1 + c2 + c3 + c4 + c5 = 11) :
    ∃ k0 k1 k2 k3 k4 k5, k0 ≤ c0 ∧ k1 ≤ c1 ∧ k2 ≤ c2 ∧ k3 ≤ c3 ∧ k4 ≤ c4 ∧ k5 ≤ c5 ∧
      (k1 + 2*k2 + 3*k3 + 4*k4 + 5*k5) % 6 = 0 ∧ (k0+k1+k2+k3+k4+k5) % 4 = 2 := by
  have hA := allBad2_true
  have h0 : c0 < 12 := le12 c0 (c1 + c2 + c3 + c4 + c5) (by rw [← h]; lib_nat)
  have h1 : c1 < 12 := le12 c1 (c0 + c2 + c3 + c4 + c5) (by rw [← h]; lib_nat)
  have h2 : c2 < 12 := le12 c2 (c0 + c1 + c3 + c4 + c5) (by rw [← h]; lib_nat)
  have h3 : c3 < 12 := le12 c3 (c0 + c1 + c2 + c4 + c5) (by rw [← h]; lib_nat)
  have h4 : c4 < 12 := le12 c4 (c0 + c1 + c2 + c3 + c5) (by rw [← h]; lib_nat)
  have g1 := ble11 (c0+c1) (c2+c3+c4+c5) (by rw [← h]; lib_nat)
  have g2 := ble11 (c0+c1+c2) (c3+c4+c5) (by rw [← h]; lib_nat)
  have g3 := ble11 (c0+c1+c2+c3) (c4+c5) (by rw [← h]; lib_nat)
  have g4 := ble11 (c0+c1+c2+c3+c4) c5 h
  have q1 := allR_spec _ _ (allR_spec _ _ hA c0 h0) c1 h1
  have q2 := allR_spec _ _ (guard _ _ g1 q1) c2 h2
  have q3 := allR_spec _ _ (guard _ _ g2 q2) c3 h3
  have q4 := allR_spec _ _ (guard _ _ g3 q3) c4 h4
  have q5 := guard _ _ g4 q4
  have h5 : 11 - (c0+c1+c2+c3+c4) = c5 := by
    rw [← h]; exact add_sub_l _ _
  have qb : bad2 c0 c1 c2 c3 c4 c5 = true := by rw [h5] at q5; exact q5
  obtain ⟨k0, hk0, r0⟩ := anyR_spec _ _ qb
  obtain ⟨k1, hk1, r1⟩ := anyR_spec _ _ r0
  obtain ⟨k2, hk2, r2⟩ := anyR_spec _ _ r1
  obtain ⟨k3, hk3, r3⟩ := anyR_spec _ _ r2
  obtain ⟨k4, hk4, r4⟩ := anyR_spec _ _ r3
  obtain ⟨k5, hk5, r5⟩ := anyR_spec _ _ r4
  exact ⟨k0, k1, k2, k3, k4, k5, Nat.le_of_lt_succ hk0, Nat.le_of_lt_succ hk1, Nat.le_of_lt_succ hk2,
    Nat.le_of_lt_succ hk3, Nat.le_of_lt_succ hk4, Nat.le_of_lt_succ hk5,
    Nat.eq_of_beq_eq_true (and_l _ _ r5), Nat.eq_of_beq_eq_true (and_r _ _ r5)⟩

end LibAccZ6Zs11

#print axioms LibAccZ6Zs11.bad2
#print axioms LibAccZ6Zs11.allBad2
#print axioms LibAccZ6Zs11.allBad2_true
#print axioms LibAccZ6Zs11.le12
#print axioms LibAccZ6Zs11.guard
#print axioms LibAccZ6Zs11.ble11
#print axioms LibAccZ6Zs11.zs11
