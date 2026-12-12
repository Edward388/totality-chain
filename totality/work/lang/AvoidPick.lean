/-
  lang/AvoidPick — the counting step of the primitive element (TowerExists step T4): if each of M conditions
  kill t (t < M) is true for at most one n, then some n ≤ M satisfies none of them. (In the primitive element
  γ = α + cβ the condition t says α_i + cβ_j = α_k + cβ_l for one pair; it fixes c.) Proof by double counting:
      Σ_(n≤M) Σ_(t<M) [kill t n] = Σ_(t<M) Σ_(n≤M) [kill t n] ≤ M < M + 1.
    sumN, sumN_add, sumN_swap        finite sums of naturals (own recursion)
    sumN_le, sumN_zero               termwise bounds
    cnt_le_one                       a condition true for at most one n is counted at most once
    search                           Σ_(n<K) T n < K ⇒ ∃ n < K, T n = 0
    avoid                            the statement above
  Lean 4 core only; proofs by hand, no axioms.
-/

namespace AvoidPick

/-- Σ_(n<K) f n. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- [b] ∈ {0, 1}. -/
def bv : Bool → Nat
  | true => 1
  | false => 0

theorem add_comm' (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add' a).symm
  | b + 1 => congrArg Nat.succ (add_comm' a b) |>.trans (succ_add' b a).symm
where
  zero_add' : ∀ a : Nat, 0 + a = a
    | 0 => rfl
    | a + 1 => congrArg Nat.succ (zero_add' a)
  succ_add' (b : Nat) : ∀ a : Nat, (b + 1) + a = (b + a) + 1
    | 0 => rfl
    | a + 1 => congrArg Nat.succ (succ_add' b a)

theorem add_assoc' (a b : Nat) : ∀ c : Nat, a + b + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (add_assoc' a b c)

/-- (a + b) + (c + d) = (a + c) + (b + d). -/
theorem add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc' a b (c + d), ← add_assoc' b c d, add_comm' b c, add_assoc' c b d, ← add_assoc' a c (b + d)]

theorem sumN_add (f g : Nat → Nat) : ∀ K : Nat, sumN (fun n => f n + g n) K = sumN f K + sumN g K
  | 0 => rfl
  | K + 1 => by
    show sumN (fun n => f n + g n) K + (f K + g K) = (sumN f K + f K) + (sumN g K + g K)
    rw [sumN_add f g K, add4]

theorem sumN_swap (x : Nat → Nat → Nat) (M : Nat) : ∀ K : Nat,
    sumN (fun n => sumN (fun t => x t n) M) K = sumN (fun t => sumN (fun n => x t n) K) M
  | 0 => (sumN_zero' M).symm
  | K + 1 => by
    show sumN (fun n => sumN (fun t => x t n) M) K + sumN (fun t => x t K) M
      = sumN (fun t => sumN (fun n => x t n) K + x t K) M
    rw [sumN_swap x M K, sumN_add]
where
  sumN_zero' : ∀ M : Nat, sumN (fun _ => 0) M = 0
    | 0 => rfl
    | M + 1 => congrArg (fun y => y + 0) (sumN_zero' M)

theorem add_le_add' {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (le_add_r h1 c) (le_add_l h2 b)
where
  le_add_r {a b : Nat} (h : a ≤ b) : ∀ c : Nat, a + c ≤ b + c
    | 0 => h
    | c + 1 => Nat.succ_le_succ (le_add_r h c)
  le_add_l {c d : Nat} (h : c ≤ d) : ∀ b : Nat, b + c ≤ b + d
    | 0 => by rw [add_comm'.zero_add', add_comm'.zero_add']; exact h
    | b + 1 => by
      rw [add_comm'.succ_add' b c, add_comm'.succ_add' b d]
      exact Nat.succ_le_succ (le_add_l h b)

/-- termwise g t ≤ 1 for t < M gives Σ_(t<M) g t ≤ M. -/
theorem sumN_le (g : Nat → Nat) : ∀ M : Nat, (∀ t, t < M → g t ≤ 1) → sumN g M ≤ M
  | 0, _ => Nat.le_refl 0
  | M + 1, h => add_le_add' (sumN_le g M (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h M (Nat.lt_succ_self M))

/-- a zero sum has zero terms. -/
theorem sumN_zero (g : Nat → Nat) : ∀ M : Nat, sumN g M = 0 → ∀ t, t < M → g t = 0
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | M + 1, h, t, ht => by
    have hs : sumN g M + g M = 0 := h
    have hgM : g M = 0 := match hg : g M with
      | 0 => rfl
      | k + 1 => by rw [hg] at hs; exact Nat.noConfusion hs
    have hS : sumN g M = 0 := by rw [hgM] at hs; exact hs
    match Nat.lt_or_ge t M with
    | Or.inl hl => exact sumN_zero g M hS t hl
    | Or.inr hr =>
      have e : t = M := Nat.le_antisymm (Nat.le_of_lt_succ ht) hr
      rw [e]; exact hgM

/-- all terms below N are 0 gives a zero count. -/
theorem cnt_zero (f : Nat → Bool) : ∀ N : Nat, (∀ n, n < N → f n = false) → sumN (fun n => bv (f n)) N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show sumN (fun n => bv (f n)) N + bv (f N) = 0
    rw [cnt_zero f N (fun n hn => h n (Nat.lt_succ_of_lt hn)), h N (Nat.lt_succ_self N)]
    rfl

/-- **a condition true for at most one n is counted at most once**. -/
theorem cnt_le_one (f : Nat → Bool) (u : ∀ n n', f n = true → f n' = true → n = n') :
    ∀ N : Nat, sumN (fun n => bv (f n)) N ≤ 1
  | 0 => Nat.zero_le 1
  | N + 1 => by
    show sumN (fun n => bv (f n)) N + bv (f N) ≤ 1
    match hN : f N with
    | true =>
      have z : sumN (fun n => bv (f n)) N = 0 := cnt_zero f N (fun n hn =>
        match hn' : f n with
        | false => rfl
        | true => absurd ((u n N hn' hN) ▸ hn) (Nat.lt_irrefl N))
      rw [z]
      exact Nat.le_refl 1
    | false => exact cnt_le_one f u N

/-- Σ_(n<K) T n < K gives a zero term. -/
theorem search (T : Nat → Nat) : ∀ K : Nat, sumN T K < K → Exists fun n : Nat => n < K ∧ T n = 0
  | 0, h => absurd h (Nat.not_lt_zero 0)
  | K + 1, h =>
    match hT : T K with
    | 0 => ⟨K, Nat.lt_succ_self K, hT⟩
    | j + 1 =>
      have h' : sumN T K + (j + 1) < K + 1 := by
        have hh : sumN T K + T K < K + 1 := h
        rw [hT] at hh
        exact hh
      have hK : sumN T K < K :=
        Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (Nat.succ_le_succ (add_le_add'.le_add_l (Nat.zero_le j) (sumN T K))) h')
      match search T K hK with
      | ⟨n, hn, hz⟩ => ⟨n, Nat.lt_succ_of_lt hn, hz⟩

/-- **avoiding M conditions**: if each condition is true for at most one n, some n ≤ M satisfies none. -/
theorem avoid (M : Nat) (kill : Nat → Nat → Bool) (u : ∀ t n n', kill t n = true → kill t n' = true → n = n') :
    Exists fun n : Nat => n < M + 1 ∧ ∀ t, t < M → kill t n = false :=
  have hsum : sumN (fun n => sumN (fun t => bv (kill t n)) M) (M + 1) < M + 1 := by
    rw [sumN_swap (fun t n => bv (kill t n)) M (M + 1)]
    exact Nat.lt_succ_of_le (sumN_le _ M (fun t _ => cnt_le_one (kill t) (u t) (M + 1)))
  match search _ (M + 1) hsum with
  | ⟨n, hn, hz⟩ => ⟨n, hn, fun t ht =>
      match hk : kill t n with
      | false => rfl
      | true => by
        have z := sumN_zero (fun t => bv (kill t n)) M hz t ht
        rw [hk] at z
        exact Nat.noConfusion z⟩

end AvoidPick

#print axioms AvoidPick.add_comm'
#print axioms AvoidPick.add_assoc'
#print axioms AvoidPick.add4
#print axioms AvoidPick.sumN_add
#print axioms AvoidPick.sumN_swap
#print axioms AvoidPick.add_le_add'
#print axioms AvoidPick.sumN_le
#print axioms AvoidPick.sumN_zero
#print axioms AvoidPick.cnt_zero
#print axioms AvoidPick.cnt_le_one
#print axioms AvoidPick.search
#print axioms AvoidPick.avoid
