/-
  lib/acc/AccAvgPigeon.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 101: averaging pigeonhole.
  For f with f i < M (i < N), the class counts cnt f v N add up to N (tot_eq), and some class has at least N / M
  members: N ≤ cnt f v N · M (avg_class). Applied (not done here) to the row codes u(x) < 2^s and the column codes v(y) < 2^s
  of a SYM∘AND it gives the trivial rectangle of size ≥ N²/4^s on which the sum matrix is constant — the bound that
  the narrow-window rectangle of wall W26 must improve to N²/2^{polylog s}.
    ind, cnt, hits, tot, beq_ne, beq_self, hits_le, hits_lt, tot_step, tot_zero, tot_eq, avg_le, avg_class
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBMod

namespace LibAccAvgPigeon

def ind : Bool → Nat
  | true => 1
  | false => 0

def cnt (f : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => cnt f v N + ind (Nat.beq (f N) v)

def hits (x : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => hits x M + ind (Nat.beq x M)

def tot (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | M + 1, N => tot f M N + cnt f M N

theorem beq_ne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => beq_ne a b (fun e => h (congrArg (· + 1) e))

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem hits_le (x : Nat) : ∀ M, M ≤ x → hits x M = 0
  | 0, _ => rfl
  | M + 1, h => by
    show hits x M + ind (Nat.beq x M) = 0
    rw [hits_le x M (Nat.le_trans (Nat.le_succ M) h), beq_ne x M (fun e => Nat.lt_irrefl M (e ▸ h))]
    rfl

theorem hits_lt (x : Nat) : ∀ M, x < M → hits x M = 1
  | 0, h => absurd h (Nat.not_lt_zero x)
  | M + 1, h => by
    show hits x M + ind (Nat.beq x M) = 1
    match Nat.le.dest (Nat.le_of_lt_succ h) with
    | ⟨0, hc⟩ =>
      have e : x = M := hc
      rw [hits_le x M (Nat.le_of_eq e.symm), e, beq_self M]
      rfl
    | ⟨c + 1, hc⟩ =>
      have hl : x < M := Nat.le.intro (show x + 1 + c = M by rw [← hc]; lib_nat)
      rw [hits_lt x M hl, beq_ne x M (fun e => Nat.lt_irrefl x (e ▸ hl : x < x))]
      rfl

theorem tot_step (f : Nat → Nat) (N : Nat) : ∀ M, tot f M (N + 1) = tot f M N + hits (f N) M
  | 0 => rfl
  | M + 1 => by
    show tot f M (N + 1) + (cnt f M N + ind (Nat.beq (f N) M)) = tot f M N + cnt f M N + (hits (f N) M + ind (Nat.beq (f N) M))
    rw [tot_step f N M]
    generalize tot f M N = a
    generalize cnt f M N = b
    generalize hits (f N) M = c
    generalize ind (Nat.beq (f N) M) = d
    lib_nat

theorem tot_zero (f : Nat → Nat) : ∀ M, tot f M 0 = 0
  | 0 => rfl
  | M + 1 => congrArg (· + 0) (tot_zero f M)

/-- **The class counts add up to N.** -/
theorem tot_eq (f : Nat → Nat) (M : Nat) : ∀ N, (∀ i, i < N → f i < M) → tot f M N = N
  | 0, _ => tot_zero f M
  | N + 1, h => by
    rw [tot_step, tot_eq f M N (fun i hi => h i (Nat.lt_succ_of_lt hi)), hits_lt _ M (h N (Nat.lt_succ_self N))]

/-- **Some class is at least the average.** -/
theorem avg_le (f : Nat → Nat) (N : Nat) : ∀ M, ∃ v, v < M + 1 ∧ tot f (M + 1) N ≤ cnt f v N * (M + 1)
  | 0 => ⟨0, Nat.zero_lt_one, Nat.le_refl _⟩
  | M + 1 => by
    obtain ⟨v, hv, hv'⟩ := avg_le f N M
    cases hb : Nat.ble (cnt f (M + 1) N) (cnt f v N) with
    | true =>
      exact ⟨v, Nat.lt_succ_of_lt hv, Nat.add_le_add hv' (LibAccBMod.le_of_ble _ _ hb)⟩
    | false =>
      have hlt := LibAccBMod.lt_of_ble_false _ _ hb
      exact ⟨M + 1, Nat.lt_succ_self _, Nat.add_le_add
        (Nat.le_trans hv' (Nat.mul_le_mul_right _ (Nat.le_of_lt hlt))) (Nat.le_refl _)⟩

/-- **Averaging pigeonhole: some class has at least N / (M + 1) members.** -/
theorem avg_class (f : Nat → Nat) (M N : Nat) (h : ∀ i, i < N → f i < M + 1) :
    ∃ v, v < M + 1 ∧ N ≤ cnt f v N * (M + 1) := by
  obtain ⟨v, hv, hv'⟩ := avg_le f N M
  rw [tot_eq f (M + 1) N h] at hv'
  exact ⟨v, hv, hv'⟩

end LibAccAvgPigeon

#print axioms LibAccAvgPigeon.beq_ne
#print axioms LibAccAvgPigeon.beq_self
#print axioms LibAccAvgPigeon.hits_le
#print axioms LibAccAvgPigeon.hits_lt
#print axioms LibAccAvgPigeon.tot_step
#print axioms LibAccAvgPigeon.tot_zero
#print axioms LibAccAvgPigeon.tot_eq
#print axioms LibAccAvgPigeon.avg_le
#print axioms LibAccAvgPigeon.avg_class
