/-
  lib/acc/AccGTPigeon.lean — T46 shared library, P vs NP cell 5' (round 1617): the counting step behind the
  Grolmusz–Tardos clustering (SIAM J. Comput. 29 (2000), Lemma 3.4, p. 1214, "a list of coefficients that are most
  popular"). Among the first N coefficients a_0, …, a_(N−1) read modulo m, the counts cntV v N of each residue v < m add
  up to N (sum_cnt); so if N > m · k some residue v < m occurs more than k times (pigeon). With k = m − 1 this gives
  m variables sharing one coefficient modulo m, which AccGTClust.clust_m merges into an invisible class.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN

namespace LibAccGTPigeon
open LibMod

/-- Σ_{v<M} f v. -/
def sumV (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => sumV f M + f M

/-- the indicator of x = v. -/
def ind (x v : Nat) : Nat := cond (Nat.beq x v) 1 0

/-- how many of a_0, …, a_(N−1) are ≡ v (mod m). -/
def cntV (m : Nat) (a : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => cntV m a v N + ind (md m (a N)) v

theorem sumV_add (f g : Nat → Nat) : ∀ M, sumV (fun v => f v + g v) M = sumV f M + sumV g M
  | 0 => rfl
  | M + 1 => by
    show sumV (fun v => f v + g v) M + (f M + g M) = sumV f M + f M + (sumV g M + g M)
    rw [sumV_add f g M]
    generalize sumV f M = A
    generalize sumV g M = B
    generalize f M = c
    generalize g M = d
    lib_nat

theorem ind_ne {x v : Nat} (h : x ≠ v) : ind x v = 0 := by
  unfold ind
  cases hb : Nat.beq x v with
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

theorem ind_self (x : Nat) : ind x x = 1 := by
  show cond (Nat.beq x x) 1 0 = 1
  rw [beq_self x]
  rfl

theorem sumI_lo (x : Nat) : ∀ M, M ≤ x → sumV (ind x) M = 0
  | 0, _ => rfl
  | M + 1, h => by
    show sumV (ind x) M + ind x M = 0
    rw [sumI_lo x M (Nat.le_of_succ_le h), ind_ne (Nat.ne_of_gt h)]

theorem sumI_hi (x : Nat) : ∀ j, sumV (ind x) (x + 1 + j) = 1
  | 0 => by
    show sumV (ind x) x + ind x x = 1
    rw [sumI_lo x x (Nat.le_refl x), ind_self]
  | j + 1 => by
    show sumV (ind x) (x + 1 + j) + ind x (x + 1 + j) = 1
    have hne : x ≠ x + 1 + j := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_add_right _ _))
    rw [sumI_hi x j, ind_ne hne]

/-- a value below M is counted exactly once. -/
theorem sumI_one (x M : Nat) (h : x < M) : sumV (ind x) M = 1 := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  have e : x + 1 + j = M := hj
  rw [← e]
  exact sumI_hi x j

/-- **the residue counts add up to N.** -/
theorem sum_cnt (m : Nat) (hm : 0 < m) (a : Nat → Nat) : ∀ N, sumV (fun v => cntV m a v N) m = N
  | 0 => by
    show sumV (fun _ => 0) m = 0
    exact sumI_zero m
  | N + 1 => by
    show sumV (fun v => cntV m a v N + ind (md m (a N)) v) m = N + 1
    rw [sumV_add (fun v => cntV m a v N) (fun v => ind (md m (a N)) v) m, sum_cnt m hm a N]
    show N + sumV (ind (md m (a N))) m = N + 1
    rw [sumI_one (md m (a N)) m (md_lt hm (a N))]
where
  sumI_zero : ∀ M, sumV (fun _ => 0) M = 0
    | 0 => rfl
    | M + 1 => by
      show sumV (fun _ => 0) M + 0 = 0
      rw [sumI_zero M]

/-- if every f v (v < M) is at most k then the sum is at most M · k; contrapositive search. -/
theorem ex_big (f : Nat → Nat) (k : Nat) : ∀ M, M * k < sumV f M → ∃ v, v < M ∧ k < f v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, h => by
    match Nat.lt_or_ge k (f M) with
    | Or.inl hk => exact ⟨M, Nat.lt_succ_self M, hk⟩
    | Or.inr hk =>
      have h' : M * k + k < sumV f M + f M := by
        have e : (M + 1) * k = M * k + k := Nat.succ_mul M k
        rw [← e]; exact h
      have h2 : M * k + f M < sumV f M + f M :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hk (M * k)) h'
      have h3 : M * k < sumV f M := Nat.lt_of_add_lt_add_right h2
      obtain ⟨v, hv, hb⟩ := ex_big f k M h3
      exact ⟨v, Nat.lt_succ_of_lt hv, hb⟩

/-- **pigeonhole: if N > m · k, some residue v < m occurs among a_0, …, a_(N−1) more than k times.** -/
theorem pigeon (m : Nat) (hm : 0 < m) (a : Nat → Nat) (k N : Nat) (hN : m * k < N) :
    ∃ v, v < m ∧ k < cntV m a v N := by
  have h : m * k < sumV (fun v => cntV m a v N) m := by rw [sum_cnt m hm a N]; exact hN
  exact ex_big (fun v => cntV m a v N) k m h

end LibAccGTPigeon

#print axioms LibAccGTPigeon.sumV_add
#print axioms LibAccGTPigeon.ind_ne
#print axioms LibAccGTPigeon.ind_self
#print axioms LibAccGTPigeon.sumI_lo
#print axioms LibAccGTPigeon.sumI_hi
#print axioms LibAccGTPigeon.sumI_one
#print axioms LibAccGTPigeon.sum_cnt
#print axioms LibAccGTPigeon.ex_big
#print axioms LibAccGTPigeon.pigeon
