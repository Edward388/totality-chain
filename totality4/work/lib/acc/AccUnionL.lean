/-
  lib/acc/AccUnionL.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): the union bound over
  gates for explicit seed lists. A circuit seed is a G-list of per-gate seeds from L (the list tupL L G); it is bad
  when the seed of some gate i is bad for that gate (anyBadL). If every gate has at most c bad seeds in L and
  N = |L|, then N · #bad ≤ G · c · N^G (union_bound), and 2 G c < N gives 2 · #bad < N^G = #seeds (maj_cond), the
  hypothesis of the top majority (AccTopOne.top_one through the good count).
    anyBadL, bv_or_le          some gate bad; [a ∨ b] ≤ [a] + [b]
    sumS_add, sumS_le_add      sums of sums
    union_bound                N · #bad ≤ G · c · N^G
    maj_cond                   2 G c < N  ⇒  2 · #bad < N^G
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqOr

namespace LibAccUnionL
open LibAccSmallBias LibAccFqRounds LibAccMultilin

variable {A : Type}

/-- some gate i, i + 1, … has a bad seed. -/
def anyBadL (B : Nat → A → Bool) : Nat → List A → Bool
  | _, [] => false
  | i, a :: σ => B i a || anyBadL B (i + 1) σ

theorem bv_or_le (a b : Bool) : bv (a || b) ≤ bv a + bv b := by cases a <;> cases b <;> decide

theorem sumS_le_add {B : Type} (S T U : B → Nat) (h : ∀ b, S b ≤ T b + U b) :
    ∀ l : List B, sumS S l ≤ sumS T l + sumS U l
  | [] => Nat.le_refl 0
  | b :: l => by
    show S b + sumS S l ≤ T b + sumS T l + (U b + sumS U l)
    have := Nat.add_le_add (h b) (sumS_le_add S T U h l)
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    generalize T b = x; generalize U b = y; generalize sumS T l = z; generalize sumS U l = w; lib_nat

theorem sumS_const {B : Type} (c : Nat) : ∀ l : List B, sumS (fun _ => c) l = sumS (fun _ => 1) l * c
  | [] => by show 0 = 0 * c; rw [Nat.zero_mul]
  | _ :: l => by
    show c + sumS (fun _ => c) l = (1 + sumS (fun _ => 1) l) * c
    rw [sumS_const c l]; generalize sumS (fun _ => 1) l = u; lib_nat

theorem sumS_le {B : Type} {S T : B → Nat} (h : ∀ b, S b ≤ T b) : ∀ l : List B, sumS S l ≤ sumS T l
  | [] => Nat.le_refl 0
  | b :: l => Nat.add_le_add (h b) (sumS_le h l)

/-- **Union bound over gates.** -/
theorem union_bound (L : List A) (B : Nat → A → Bool) (c : Nat) (hc : ∀ i, sumS (fun a => bv (B i a)) L ≤ c) :
    ∀ G i, sumS (fun _ => 1) L * sumS (fun σ => bv (anyBadL B i σ)) (tupL L G) ≤ G * c * sumS (fun _ => 1) L ^ G
  | 0, _ => by show _ * bv false ≤ 0 * c * 1; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | G + 1, i => by
    have ih := union_bound L B c hc G (i + 1)
    have hN := len_tup L G
    generalize hn : sumS (fun _ => 1) L = N at ih hN ⊢
    show N * sumS (fun σ => bv (anyBadL B i σ)) (bindL (fun a => mapL (fun τ => a :: τ) (tupL L G)) L) ≤ (G + 1) * c * (N ^ G * N)
    rw [sumS_bind]
    have h1 : ∀ a, sumS (fun σ => bv (anyBadL B i σ)) (mapL (fun τ => a :: τ) (tupL L G)) ≤
        bv (B i a) * N ^ G + sumS (fun σ => bv (anyBadL B (i + 1) σ)) (tupL L G) := fun a => by
      rw [sumS_map]
      show sumS (fun τ => bv (B i a || anyBadL B (i + 1) τ)) (tupL L G) ≤ _
      refine Nat.le_trans (sumS_le_add _ (fun _ => bv (B i a)) _ (fun τ => bv_or_le _ _) (tupL L G)) ?_
      rw [sumS_const, hN]
      exact Nat.add_le_add_right (Nat.le_of_eq (Nat.mul_comm _ _)) _
    have h2 := sumS_le h1 L
    rw [sumS_le_add_eq] at h2
    have hc' : sumS (fun a => bv (B i a) * N ^ G) L ≤ c * N ^ G := by
      rw [sumS_mul (fun a => bv (B i a)) (N ^ G)]; exact Nat.mul_le_mul_right _ (hc i)
    rw [sumS_const, hn] at h2
    generalize sumS (fun σ => bv (anyBadL B (i + 1) σ)) (tupL L G) = S at ih h2
    generalize sumS (fun a => sumS (fun σ => bv (anyBadL B i σ)) (mapL (fun τ => a :: τ) (tupL L G))) L = T at h2 ⊢
    generalize sumS (fun a => bv (B i a) * N ^ G) L = U at h2 hc'
    have h3 : N * T ≤ N * U + N * (N * S) := by
      have := Nat.mul_le_mul_left N h2
      refine Nat.le_trans this (Nat.le_of_eq ?_); lib_nat
    refine Nat.le_trans h3 ?_
    have h4 : N * U ≤ c * (N ^ G * N) := by
      have := Nat.mul_le_mul_left N hc'
      refine Nat.le_trans this (Nat.le_of_eq ?_); generalize N ^ G = M; lib_nat
    have h5 : N * (N * S) ≤ G * c * (N ^ G * N) := by
      have := Nat.mul_le_mul_left N ih
      refine Nat.le_trans this (Nat.le_of_eq ?_); generalize N ^ G = M; lib_nat
    refine Nat.le_trans (Nat.add_le_add h4 h5) (Nat.le_of_eq ?_)
    generalize N ^ G * N = M; lib_nat
where
  sumS_le_add_eq {S T : A → Nat} (l : List A) : sumS (fun a => S a + T a) l = sumS S l + sumS T l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      show S a + T a + sumS (fun a => S a + T a) l = S a + sumS S l + (T a + sumS T l)
      rw [ih]; generalize S a = x; generalize T a = y; generalize sumS S l = z; generalize sumS T l = w; lib_nat

theorem pow_pos' {N : Nat} (hN : 0 < N) : ∀ G, 0 < N ^ G
  | 0 => Nat.zero_lt_one
  | G + 1 => Nat.mul_pos (pow_pos' hN G) hN

/-- **Majority condition.** -/
theorem maj_cond (L : List A) (B : Nat → A → Bool) (c G : Nat) (hc : ∀ i, sumS (fun a => bv (B i a)) L ≤ c)
    (h : 2 * G * c < sumS (fun _ => 1) L) :
    2 * sumS (fun σ => bv (anyBadL B 0 σ)) (tupL L G) < sumS (fun _ => 1) L ^ G := by
  have hu := union_bound L B c hc G 0
  generalize sumS (fun _ => 1) L = N at hu h ⊢
  generalize sumS (fun σ => bv (anyBadL B 0 σ)) (tupL L G) = S at hu ⊢
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hM : 0 < N ^ G := pow_pos' hN G
  cases Nat.lt_or_ge (2 * S) (N ^ G) with
  | inl hl => exact hl
  | inr hge =>
    exfalso
    have a1 : N * N ^ G ≤ N * (2 * S) := Nat.mul_le_mul_left N hge
    have a2 : N * (2 * S) ≤ 2 * (G * c * N ^ G) := by
      have := Nat.mul_le_mul_left 2 hu
      refine Nat.le_trans (Nat.le_of_eq ?_) this; lib_nat
    have a3 : 2 * (G * c * N ^ G) < N * N ^ G := by
      have := Nat.mul_lt_mul_of_pos_right h hM
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) this; generalize N ^ G = M; lib_nat
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans a1 a2) a3)

end LibAccUnionL

#print axioms LibAccUnionL.bv_or_le
#print axioms LibAccUnionL.sumS_le_add
#print axioms LibAccUnionL.sumS_const
#print axioms LibAccUnionL.sumS_le
#print axioms LibAccUnionL.union_bound
#print axioms LibAccUnionL.pow_pos'
#print axioms LibAccUnionL.maj_cond
