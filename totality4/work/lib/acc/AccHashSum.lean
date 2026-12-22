import lib.acc.AccDep2Sep
/-
  lib/acc/AccHashSum.lean — T46 shared library, P vs NP cell 5' (round 370, wall W60: tools for the hash average).
  Finite sums gsum f N = sum of f i for i < N: additivity (gsum_add), swapping a double sum (gsum_swap), point
  evaluation (gsum_pt), and reindexing along a bijection of [0, M) given with its inverse (reindex) — no permutation
  theory. Factorials: every e + 1 ≤ n divides n! (dvd_fact), and modulo M = (e + 1) q + 1 the number e q + 1 is an
  explicit inverse of e + 1 (inv_eq), so with M = n! + 1 every difference of two inputs < n is invertible mod M.
    gsum_add, gsum_swap, gsum_pt, beq_iff_inv, reindex, dvd_fact, inv_eq, fact_pos, fact_ge
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccHashSum
open LibMod
open LibAccMod2Affine (beq_ne)
open LibAccDep2Sep (gsum gsum_congr)

theorem gsum_add (a b : Nat → Nat) : ∀ N, gsum (fun y => a y + b y) N = gsum a N + gsum b N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun y => a y + b y) N + (a N + b N) = gsum a N + a N + (gsum b N + b N)
    rw [gsum_add a b N]
    generalize gsum a N = A
    generalize gsum b N = B
    lib_nat

theorem gsum_swap (f : Nat → Nat → Nat) (P : Nat) : ∀ N,
    gsum (fun x => gsum (f x) P) N = gsum (fun y => gsum (fun x => f x y) N) P
  | 0 => by
    show 0 = gsum (fun _ => 0) P
    have z : ∀ m, gsum (fun _ => 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => show gsum (fun _ => 0) m + 0 = 0; rw [ih]
    rw [z P]
  | N + 1 => by
    show gsum (fun x => gsum (f x) P) N + gsum (f N) P = gsum (fun y => gsum (fun x => f x y) N + f N y) P
    rw [gsum_swap f P N, gsum_add]

theorem gsum_pt (v : Nat → Nat) (a : Nat) : ∀ N, a < N → gsum (fun y => cond (Nat.beq a y) (v y) 0) N = v a
  | 0, h => absurd h (Nat.not_lt_zero a)
  | N + 1, h => by
    show gsum (fun y => cond (Nat.beq a y) (v y) 0) N + cond (Nat.beq a N) (v N) 0 = v a
    match Nat.lt_or_ge a N with
    | .inl l =>
      rw [gsum_pt v a N l, beq_ne (Nat.ne_of_lt l)]
      rfl
    | .inr g =>
      have e : a = N := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      subst e
      have z : ∀ m, m ≤ a → gsum (fun y => cond (Nat.beq a y) (v y) 0) m = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          show gsum (fun y => cond (Nat.beq a y) (v y) 0) m + cond (Nat.beq a m) (v m) 0 = 0
          rw [ih (Nat.le_of_succ_le hm), beq_ne (Nat.ne_of_gt hm)]
          rfl
      rw [z a (Nat.le_refl a), beq_self]
      show 0 + v a = v a
      rw [Nat.zero_add]

theorem beq_iff_inv (φ ψ : Nat → Nat) (M : Nat) (h1 : ∀ x, x < M → ψ (φ x) = x) (h2 : ∀ y, y < M → φ (ψ y) = y)
    (x y : Nat) (hx : x < M) (hy : y < M) : Nat.beq (φ x) y = Nat.beq (ψ y) x := by
  cases q : Nat.beq (φ x) y
  · cases q' : Nat.beq (ψ y) x
    · rfl
    · have e := beq_true q'
      rw [← e, h2 y hy, beq_self] at q
      exact absurd q (fun w => Bool.noConfusion w)
  · have e := beq_true q
    rw [← e, h1 x hx, beq_self]

/-- **Reindexing along a bijection of [0, M) given with its inverse.** -/
theorem reindex (φ ψ : Nat → Nat) (g : Nat → Nat) (M : Nat) (hφ : ∀ x, x < M → φ x < M) (hψ : ∀ y, y < M → ψ y < M)
    (h1 : ∀ x, x < M → ψ (φ x) = x) (h2 : ∀ y, y < M → φ (ψ y) = y) :
    gsum (fun x => g (φ x)) M = gsum g M := by
  have s1 : gsum (fun x => g (φ x)) M = gsum (fun x => gsum (fun y => cond (Nat.beq (φ x) y) (g y) 0) M) M :=
    gsum_congr _ _ M (fun x hx => (gsum_pt g (φ x) M (hφ x hx)).symm)
  rw [s1, gsum_swap (fun x y => cond (Nat.beq (φ x) y) (g y) 0) M M]
  apply gsum_congr
  intro y hy
  have s2 : gsum (fun x => cond (Nat.beq (φ x) y) (g y) 0) M = gsum (fun x => cond (Nat.beq (ψ y) x) ((fun _ => g y) x) 0) M :=
    gsum_congr _ _ M (fun x hx => by rw [beq_iff_inv φ ψ M h1 h2 x y hx hy])
  rw [s2, gsum_pt (fun _ => g y) (ψ y) M (hψ y hy)]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_pos (fact_pos n) (Nat.succ_pos n)

theorem fact_ge : ∀ n, n ≤ fact n
  | 0 => Nat.zero_le 1
  | n + 1 => by
    show n + 1 ≤ fact n * (n + 1)
    have h := Nat.mul_le_mul_right (n + 1) (fact_pos n)
    rw [Nat.one_mul] at h
    exact h

theorem dvd_fact : ∀ n e, e < n → ∃ q, fact n = (e + 1) * q
  | 0, e, h => absurd h (Nat.not_lt_zero e)
  | n + 1, e, h => by
    match Nat.lt_or_ge e n with
    | .inl l =>
      match dvd_fact n e l with
      | ⟨q, hq⟩ => exact ⟨q * (n + 1), by show fact n * (n + 1) = _; rw [hq]; lib_nat⟩
    | .inr g =>
      have ee : e = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      subst ee
      exact ⟨fact e, by show fact e * (e + 1) = (e + 1) * fact e; rw [Nat.mul_comm]⟩

/-- **An explicit inverse:** (e + 1) (e q + 1) = e M + 1 when M = (e + 1) q + 1. -/
theorem inv_eq (e q : Nat) : (e + 1) * (e * q + 1) = e * ((e + 1) * q + 1) + 1 := by lib_nat

end LibAccHashSum

#print axioms LibAccHashSum.gsum_add
#print axioms LibAccHashSum.gsum_swap
#print axioms LibAccHashSum.gsum_pt
#print axioms LibAccHashSum.beq_iff_inv
#print axioms LibAccHashSum.reindex
#print axioms LibAccHashSum.fact_pos
#print axioms LibAccHashSum.fact_ge
#print axioms LibAccHashSum.dvd_fact
#print axioms LibAccHashSum.inv_eq
