/-
  lib/acc/AccF2Bal.lean — T46 shared library, P vs NP cell 5' (round 1376, ladder Z1 for zs4_z2: the dimension bound for
  self-orthogonal binary codes by counting). For a 0/1 vector v (v : Nat -> Bool, first N coordinates), cnt N v b counts
  the x in {0,1}^N whose inner product with v has parity b, by the recursion over the last coordinate. bal: if some
  coordinate of v below N is 1, both parities are hit equally often (2^(N-1) each, cnt_half); zero_all: if v vanishes
  below N, every x has parity 0 (cnt N v false = 2^N). These are the Z_2 character sums used to count V-perp.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Wt
namespace LibAccF2Bal
set_option autoImplicit false

/-- number of x in {0,1}^N with parity of (x . v) restricted to the first N coordinates equal to b. -/
def cnt : Nat → (Nat → Bool) → Bool → Nat
  | 0, _, b => cond b 0 1
  | N + 1, v, b => cnt N v b + cnt N v (xor b (v N))

theorem tot (v : Nat → Bool) : ∀ N b, cnt N v b + cnt N v (!b) = 2 ^ N
  | 0, b => by cases b <;> rfl
  | N + 1, b => by
    show cnt N v b + cnt N v (xor b (v N)) + (cnt N v (!b) + cnt N v (xor (!b) (v N))) = 2 ^ (N + 1)
    have h1 := tot v N b
    have h2 := tot v N (xor b (v N))
    have e : xor (!b) (v N) = !(xor b (v N)) := by cases b <;> cases v N <;> rfl
    rw [e, Nat.pow_succ]
    calc cnt N v b + cnt N v (xor b (v N)) + (cnt N v (!b) + cnt N v (!xor b (v N)))
        = (cnt N v b + cnt N v (!b)) + (cnt N v (xor b (v N)) + cnt N v (!xor b (v N))) := by
          generalize cnt N v b = p; generalize cnt N v (xor b (v N)) = q
          generalize cnt N v (!b) = r; generalize cnt N v (!xor b (v N)) = s; lib_nat
      _ = 2 ^ N * 2 := by rw [h1, h2]; lib_nat

/-- if v vanishes on the first N coordinates, every x has parity false. -/
theorem zero_all (v : Nat → Bool) : ∀ N, (∀ i, i < N → v i = false) → cnt N v false = 2 ^ N ∧ cnt N v true = 0
  | 0, _ => ⟨rfl, rfl⟩
  | N + 1, h => by
    have ih := zero_all v N (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hN : v N = false := h N (Nat.lt_succ_self N)
    refine ⟨?_, ?_⟩
    · show cnt N v false + cnt N v (xor false (v N)) = 2 ^ (N + 1)
      rw [hN]; show cnt N v false + cnt N v false = 2 ^ (N + 1)
      rw [ih.1, Nat.pow_succ]; lib_nat
    · show cnt N v true + cnt N v (xor true (v N)) = 0
      rw [hN]; show cnt N v true + cnt N v true = 0
      rw [ih.2]

/-- **balance**: if v has a 1 below N, both parities are equally frequent. -/
theorem bal (v : Nat → Bool) : ∀ N, (Exists fun i => i < N ∧ v i = true) → cnt N v false = cnt N v true
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | N + 1, ⟨i, hi, hv⟩ => by
    show cnt N v false + cnt N v (xor false (v N)) = cnt N v true + cnt N v (xor true (v N))
    cases hN : v N with
    | true =>
      show cnt N v false + cnt N v true = cnt N v true + cnt N v false
      exact Nat.add_comm _ _
    | false =>
      show cnt N v false + cnt N v false = cnt N v true + cnt N v true
      have hlt : i < N := by
        cases Nat.lt_or_ge i N with
        | inl h => exact h
        | inr h =>
          have : i = N := Nat.le_antisymm (Nat.le_of_lt_succ hi) h
          rw [this, hN] at hv; exact nomatch hv
      rw [bal v N ⟨i, hlt, hv⟩]

/-- each parity is hit 2^(N-1) times: 2 * cnt = 2^N. -/
theorem cnt_half (v : Nat → Bool) (N : Nat) (h : Exists fun i => i < N ∧ v i = true) (b : Bool) :
    2 * cnt N v b = 2 ^ N := by
  have t := tot v N b
  have e : cnt N v b = cnt N v (!b) := by
    cases b with
    | false => exact bal v N h
    | true => exact (bal v N h).symm
  rw [← t, ← e]; lib_nat

end LibAccF2Bal

#print axioms LibAccF2Bal.bal
#print axioms LibAccF2Bal.cnt_half
#print axioms LibAccF2Bal.zero_all
#print axioms LibAccF2Bal.tot
