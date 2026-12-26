import lib.acc.AccHashCnt
/-
  lib/acc/AccHashAvg.lean — T46 shared library, P vs NP cell 5' (round 372, wall W60: averages over the hash family).
  With M = n! + 1 and X_{α,β} = {j < n : (α j + β) mod M < K}: the total of |X| over all α, β < M is n M K (sumX),
  and for a gate with input predicate N the total of its X-pairs is (number of N-pairs) K^2 (sumP). A gate with at
  least two X-inputs has at least one X-pair (bad_le), so the bad gates are bounded by pairs pointwise.
    gsum_le, gsum_mul, gsum_zero, cnt_le_pairs, bad_le, swap3, sumX, pair_term, sumP
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccHashAvg
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap fact dvd_fact inv_eq)
open LibAccHashCnt (ind one_cnt pair_cnt)

theorem gsum_le (f g : Nat → Nat) : ∀ N, (∀ i, i < N → f i ≤ g i) → gsum f N ≤ gsum g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => Nat.add_le_add (gsum_le f g N (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self N)))) (h N (Nat.lt_succ_self N))

theorem gsum_mul (c : Nat) (f : Nat → Nat) : ∀ N, gsum (fun i => c * f i) N = c * gsum f N
  | 0 => (Nat.mul_zero c).symm
  | N + 1 => by
    show gsum (fun i => c * f i) N + c * f N = c * (gsum f N + f N)
    rw [gsum_mul c f N, Nat.mul_add]

theorem gsum_zero : ∀ N, gsum (fun _ => 0) N = 0
  | 0 => rfl
  | N + 1 => by show gsum (fun _ => 0) N + 0 = 0; rw [gsum_zero N]

/-- count and unordered pairs of a predicate on [0, n). -/
def cX (Q : Nat → Bool) (n : Nat) : Nat := gsum (fun j => ind (Q j)) n
def pX (Q : Nat → Bool) (n : Nat) : Nat := gsum (fun j => gsum (fun j' => ind (Q j' && Q j)) j) n

theorem cnt_le_pairs (Q : Nat → Bool) : ∀ n, cX Q n ≤ pX Q n + 1
  | 0 => Nat.zero_le 1
  | n + 1 => by
    show cX Q n + ind (Q n) ≤ pX Q n + gsum (fun j' => ind (Q j' && Q n)) n + 1
    have ih := cnt_le_pairs Q n
    cases Q n
    · exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_trans ih (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
    · have e : gsum (fun j' => ind (Q j' && true)) n = cX Q n :=
        gsum_congr _ _ n (fun j' _ => by cases Q j' <;> rfl)
      rw [e]
      show cX Q n + 1 ≤ pX Q n + cX Q n + 1
      exact Nat.add_le_add_right (Nat.le_add_left _ _) 1

/-- a gate with at least two X-inputs has an X-pair. -/
theorem bad_le (Q : Nat → Bool) (n : Nat) : ind (Nat.ble 2 (cX Q n)) ≤ pX Q n := by
  cases h : Nat.ble 2 (cX Q n)
  · exact Nat.zero_le _
  · have h2 := Nat.le_of_ble_eq_true h
    have h3 := Nat.le_trans h2 (cnt_le_pairs Q n)
    exact Nat.le_of_succ_le_succ h3

theorem swap3 (f : Nat → Nat → Nat → Nat) (M n : Nat) :
    gsum (fun a => gsum (fun b => gsum (fun j => f a b j) n) M) M = gsum (fun j => gsum (fun a => gsum (fun b => f a b j) M) M) n := by
  rw [gsum_congr _ (fun a => gsum (fun j => gsum (fun b => f a b j) M) n) M
    (fun a _ => gsum_swap (fun b j => f a b j) n M)]
  exact gsum_swap (fun a j => gsum (fun b => f a b j) M) n M

def inX (m K a b : Nat) (j : Nat) : Bool := Nat.blt (md (m + 1) (a * j + b)) K

/-- **Total size:** the sum of |X_{α,β}| over α, β < M is n M K. -/
theorem sumX (m K n : Nat) (hK : K ≤ m + 1) :
    gsum (fun a => gsum (fun b => cX (inX m K a b) n) (m + 1)) (m + 1) = n * ((m + 1) * K) := by
  show gsum (fun a => gsum (fun b => gsum (fun j => ind (inX m K a b j)) n) (m + 1)) (m + 1) = _
  rw [swap3 (fun a b j => ind (inX m K a b j)) (m + 1) n,
    gsum_congr (fun j => gsum (fun a => gsum (fun b => ind (inX m K a b j)) (m + 1)) (m + 1)) (fun _ => (m + 1) * K) n
      (fun j _ => one_cnt m K j hK), LibAccHashCnt.gsum_const]

theorem pair_term (n K : Nat) (hK : K ≤ fact n + 1) (j' j : Nat) (hj : j' < j) (hjn : j < n) :
    gsum (fun a => gsum (fun b => ind (inX (fact n) K a b j' && inX (fact n) K a b j)) (fact n + 1)) (fact n + 1) = K * K := by
  match Nat.le.dest hj with
  | ⟨e, he⟩ =>
    have hen : e < n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left e (j' + 1)) (Nat.le_of_eq he)) hjn
    match dvd_fact n e hen with
    | ⟨q, hq⟩ =>
      have hd : (e + 1) * (e * q + 1) = e * (fact n + 1) + 1 := by rw [hq]; exact inv_eq e q
      have hj2 : j = j' + e + 1 := by rw [← he]; lib_nat
      subst hj2
      exact pair_cnt (fact n) K j' e (e * q + 1) e hK hd

/-- **Total pairs:** for a gate with input predicate N, the sum over α, β of its X-pairs is (N-pairs) K^2. -/
theorem sumP (n K : Nat) (hK : K ≤ fact n + 1) (N : Nat → Bool) :
    gsum (fun a => gsum (fun b => pX (fun j => N j && inX (fact n) K a b j) n) (fact n + 1)) (fact n + 1)
      = pX N n * (K * K) := by
  show gsum (fun a => gsum (fun b => gsum (fun j => gsum (fun j' =>
      ind ((N j' && inX (fact n) K a b j') && (N j && inX (fact n) K a b j))) j) n) (fact n + 1)) (fact n + 1) = _
  rw [swap3 (fun a b j => gsum (fun j' => ind ((N j' && inX (fact n) K a b j') && (N j && inX (fact n) K a b j))) j)
    (fact n + 1) n]
  show _ = gsum (fun j => gsum (fun j' => ind (N j' && N j)) j) n * (K * K)
  rw [Nat.mul_comm, ← gsum_mul]
  apply gsum_congr
  intro j hjn
  rw [gsum_congr _ (fun b' => gsum (fun b => gsum (fun j' =>
      ind ((N j' && inX (fact n) K b' b j') && (N j && inX (fact n) K b' b j))) j) (fact n + 1)) (fact n + 1)
      (fun _ _ => rfl)]
  rw [gsum_congr _ (fun a => gsum (fun j' => gsum (fun b =>
      ind ((N j' && inX (fact n) K a b j') && (N j && inX (fact n) K a b j))) (fact n + 1)) j) (fact n + 1)
      (fun a _ => gsum_swap (fun b j' => ind ((N j' && inX (fact n) K a b j') && (N j && inX (fact n) K a b j))) j (fact n + 1)),
    gsum_swap (fun a j' => gsum (fun b => ind ((N j' && inX (fact n) K a b j') && (N j && inX (fact n) K a b j))) (fact n + 1))
      j (fact n + 1), ← gsum_mul]
  apply gsum_congr
  intro j' hj'
  have pt : ∀ a b, ind ((N j' && inX (fact n) K a b j') && (N j && inX (fact n) K a b j))
      = ind (N j' && N j) * ind (inX (fact n) K a b j' && inX (fact n) K a b j) := by
    intro a b
    cases N j' <;> cases N j <;> cases inX (fact n) K a b j' <;> cases inX (fact n) K a b j <;> rfl
  rw [gsum_congr _ (fun a => ind (N j' && N j) * gsum (fun b => ind (inX (fact n) K a b j' && inX (fact n) K a b j))
      (fact n + 1)) (fact n + 1) (fun a _ => by
        rw [gsum_congr _ _ (fact n + 1) (fun b _ => pt a b), gsum_mul]),
    gsum_mul, pair_term n K hK j' j hj' hjn, Nat.mul_comm]

end LibAccHashAvg

#print axioms LibAccHashAvg.gsum_le
#print axioms LibAccHashAvg.gsum_mul
#print axioms LibAccHashAvg.gsum_zero
#print axioms LibAccHashAvg.cnt_le_pairs
#print axioms LibAccHashAvg.bad_le
#print axioms LibAccHashAvg.swap3
#print axioms LibAccHashAvg.sumX
#print axioms LibAccHashAvg.pair_term
#print axioms LibAccHashAvg.sumP
