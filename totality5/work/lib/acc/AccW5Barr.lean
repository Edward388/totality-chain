/-
  lib/acc/AccW5Barr.lean — T46 shared library, P vs NP cell 5' (round 1536, S5-d route P2, step 1). Barrington's
  construction for width 5. PL lists the identity (index 0) and the 24 five-cycles of {0,...,4} (indices 1..24);
  pa j a applies permutation j to a. With sigma = PL[1] and tau = PL[3], the sequence sigma, tau, sigma^-1, tau^-1
  is a five-cycle, and every five-cycle k is its conjugate: the tables sg, tu, sgi, tui give the conjugated
  sigma, tau and inverses for target k, iv the inverse of k (all checked by finite computation: comm_ok, iv_ok, ...).
  bp f k is the permutation program of an AND/NOT formula f for target five-cycle k: var i is one step
  (identity on x i = false, k on true), neg uses the inverse target and one constant step, and uses the commutator.
  bp_ok: running bp f k on x maps every point a < 5 to pa k a if f x is true and to a otherwise. bp_len: the
  program has at most 4^depth steps.
  Reuses allR, allR_spec (AccZ6Zs7) and blt_lt (BoolNat). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
import lib.BoolNat
import lib.acc.AccZ6Zs7
namespace LibAccW5Barr
set_option autoImplicit false
open LibAccZ6Zs7 (allR allR_spec)
open LibBoolNat (blt_lt)

def PL : List (List Nat) := [[0, 1, 2, 3, 4], [1, 2, 3, 4, 0], [1, 2, 4, 0, 3], [1, 3, 0, 4, 2], [1, 3, 4, 2, 0], [1, 4, 0, 2, 3], [1, 4, 3, 0, 2], [2, 0, 3, 4, 1], [2, 0, 4, 1, 3], [2, 3, 1, 4, 0], [2, 3, 4, 0, 1], [2, 4, 1, 0, 3], [2, 4, 3, 1, 0], [3, 0, 1, 4, 2], [3, 0, 4, 2, 1], [3, 2, 0, 4, 1], [3, 2, 4, 1, 0], [3, 4, 0, 1, 2], [3, 4, 1, 2, 0], [4, 0, 1, 2, 3], [4, 0, 3, 1, 2], [4, 2, 0, 1, 3], [4, 2, 3, 0, 1], [4, 3, 0, 2, 1], [4, 3, 1, 0, 2]]

/-- list lookup with a default (core List.getD brings in propext). -/
def gt : List Nat → Nat → Nat → Nat
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, n + 1, d => gt l n d

def gtL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, n + 1 => gtL l n

def pa (j a : Nat) : Nat := gt (gtL PL j) a a

def tb (l : List Nat) (k : Nat) : Nat := gt l k 0

def ivT : List Nat := [0, 19, 13, 8, 20, 7, 14, 5, 3, 21, 17, 15, 23, 2, 6, 11, 24, 10, 22, 1, 4, 9, 18, 12, 16]
def sgT : List Nat := [0, 14, 20, 19, 7, 13, 8, 21, 15, 17, 5, 23, 3, 10, 24, 6, 11, 22, 2, 12, 18, 4, 9, 16, 1]
def tuT : List Nat := [0, 15, 21, 24, 10, 18, 12, 22, 16, 13, 4, 19, 6, 9, 23, 1, 8, 20, 5, 11, 17, 2, 7, 14, 3]
def sgiT : List Nat := [0, 6, 4, 1, 5, 2, 3, 9, 11, 10, 7, 12, 8, 17, 16, 14, 15, 18, 13, 23, 22, 20, 21, 24, 19]
def tuiT : List Nat := [0, 11, 9, 16, 17, 22, 23, 18, 24, 2, 20, 1, 14, 21, 12, 19, 3, 4, 7, 15, 10, 13, 5, 6, 8]

def ck2 (p : Nat → Nat → Bool) : Bool := allR 25 (fun k => allR 5 (fun a => p k a))

theorem ck2_ok (p : Nat → Nat → Bool) (h : ck2 p = true) : ∀ k, k < 25 → ∀ a, a < 5 → p k a = true :=
  fun k hk a ha => allR_spec 5 _ (allR_spec 25 _ h k hk) a ha

theorem pa_lt : ∀ j, j < 25 → ∀ a, a < 5 → pa j a < 5 :=
  fun j hj a ha => blt_lt (ck2_ok (fun j a => Nat.blt (pa j a) 5) rfl j hj a ha)

theorem pa0 : ∀ a, a < 5 → pa 0 a = a :=
  fun a ha => LibMod.beq_true (allR_spec 5 (fun a => Nat.beq (pa 0 a) a) rfl a ha)

theorem tb25 (l : List Nat) (h : allR 25 (fun k => Nat.blt (tb l k) 25) = true) : ∀ k, k < 25 → tb l k < 25 :=
  fun k hk => blt_lt (allR_spec 25 _ h k hk)

theorem tb_lt : ∀ k, k < 25 → tb ivT k < 25 ∧ tb sgT k < 25 ∧ tb tuT k < 25 ∧ tb sgiT k < 25 ∧ tb tuiT k < 25 :=
  fun k hk => ⟨tb25 ivT rfl k hk, tb25 sgT rfl k hk, tb25 tuT rfl k hk, tb25 sgiT rfl k hk, tb25 tuiT rfl k hk⟩

theorem iv_ok : ∀ k, k < 25 → ∀ a, a < 5 → pa k (pa (tb ivT k) a) = a :=
  fun k hk a ha => LibMod.beq_true (ck2_ok (fun k a => Nat.beq (pa k (pa (tb ivT k) a)) a) rfl k hk a ha)

theorem sg_ok : ∀ k, k < 25 → ∀ a, a < 5 → pa (tb sgiT k) (pa (tb sgT k) a) = a :=
  fun k hk a ha => LibMod.beq_true (ck2_ok (fun k a => Nat.beq (pa (tb sgiT k) (pa (tb sgT k) a)) a) rfl k hk a ha)

theorem tu_ok : ∀ k, k < 25 → ∀ a, a < 5 → pa (tb tuiT k) (pa (tb tuT k) a) = a :=
  fun k hk a ha => LibMod.beq_true (ck2_ok (fun k a => Nat.beq (pa (tb tuiT k) (pa (tb tuT k) a)) a) rfl k hk a ha)

theorem comm_ok : ∀ k, k < 25 → ∀ a, a < 5 →
    pa (tb tuiT k) (pa (tb sgiT k) (pa (tb tuT k) (pa (tb sgT k) a))) = pa k a :=
  fun k hk a ha => LibMod.beq_true (ck2_ok
    (fun k a => Nat.beq (pa (tb tuiT k) (pa (tb sgiT k) (pa (tb tuT k) (pa (tb sgT k) a)))) (pa k a)) rfl k hk a ha)

inductive Fm where
  | var : Nat → Fm
  | neg : Fm → Fm
  | and : Fm → Fm → Fm

def ev (x : Nat → Bool) : Fm → Bool
  | .var i => x i
  | .neg f => !(ev x f)
  | .and f g => ev x f && ev x g

/-- maximum by Nat.ble (core Nat.max lemmas bring in propext). -/
def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

theorem mx_l (a b : Nat) : a ≤ mx a b := by
  unfold mx
  cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.le_of_ble_eq_true h

theorem mx_r (a b : Nat) : b ≤ mx a b := by
  unfold mx
  cases h : Nat.ble a b
  · cases Nat.lt_or_ge b a with
    | inl hl => exact Nat.le_of_lt hl
    | inr hg =>
      have e : Nat.ble a b = true := Nat.ble_eq_true_of_le hg
      rw [h] at e
      exact Bool.noConfusion e
  · exact Nat.le_refl b

def dep : Fm → Nat
  | .var _ => 0
  | .neg f => dep f + 1
  | .and f g => mx (dep f) (dep g) + 1

/-- a step (i, p0, p1) applies permutation p1 when x i is true and p0 when it is false. -/
def run (x : Nat → Bool) : List (Nat × Nat × Nat) → Nat → Nat
  | [], a => a
  | s :: P, a => run x P (pa (cond (x s.1) s.2.2 s.2.1) a)

theorem run_app (x : Nat → Bool) : ∀ (P Q : List (Nat × Nat × Nat)) (a : Nat), run x (P ++ Q) a = run x Q (run x P a)
  | [], _, _ => rfl
  | s :: P, Q, a => run_app x P Q (pa (cond (x s.1) s.2.2 s.2.1) a)

def bp : Fm → Nat → List (Nat × Nat × Nat)
  | .var i, k => [(i, 0, k)]
  | .neg f, k => bp f (tb ivT k) ++ [(0, k, k)]
  | .and f g, k => bp f (tb sgT k) ++ bp g (tb tuT k) ++ bp f (tb sgiT k) ++ bp g (tb tuiT k)

theorem cond_lt (b : Bool) (p q : Nat) (hp : p < 5) (hq : q < 5) : cond b p q < 5 := by cases b <;> assumption

theorem bp_lt (x : Nat → Bool) : ∀ (f : Fm) (k : Nat), k < 25 → ∀ a, a < 5 → run x (bp f k) a < 5 ∧
    run x (bp f k) a = cond (ev x f) (pa k a) a
  | .var i, k, hk, a, ha => by
    show pa (cond (x i) k 0) a < 5 ∧ pa (cond (x i) k 0) a = cond (x i) (pa k a) a
    cases x i
    · show pa 0 a < 5 ∧ pa 0 a = a
      rw [pa0 a ha]
      exact ⟨ha, rfl⟩
    · exact ⟨pa_lt k hk a ha, rfl⟩
  | .neg f, k, hk, a, ha => by
    have t := tb_lt k hk
    have ih := bp_lt x f (tb ivT k) t.1 a ha
    show run x (bp f (tb ivT k) ++ [(0, k, k)]) a < 5 ∧
      run x (bp f (tb ivT k) ++ [(0, k, k)]) a = cond (!(ev x f)) (pa k a) a
    rw [run_app]
    show pa (cond (x 0) k k) (run x (bp f (tb ivT k)) a) < 5 ∧
      pa (cond (x 0) k k) (run x (bp f (tb ivT k)) a) = cond (!(ev x f)) (pa k a) a
    have e : cond (x 0) k k = k := by cases x 0 <;> rfl
    rw [e, ih.2]
    cases ev x f <;> dsimp only [cond, not]
    · exact ⟨pa_lt k hk a ha, rfl⟩
    · exact ⟨by rw [iv_ok k hk a ha]; exact ha, iv_ok k hk a ha⟩
  | .and f g, k, hk, a, ha => by
    have t := tb_lt k hk
    show run x (bp f (tb sgT k) ++ bp g (tb tuT k) ++ bp f (tb sgiT k) ++ bp g (tb tuiT k)) a < 5 ∧
      run x (bp f (tb sgT k) ++ bp g (tb tuT k) ++ bp f (tb sgiT k) ++ bp g (tb tuiT k)) a
        = cond (ev x f && ev x g) (pa k a) a
    rw [run_app, run_app, run_app]
    have i1 := bp_lt x f (tb sgT k) t.2.1 a ha
    have l1 := pa_lt (tb sgT k) t.2.1 a ha
    rw [i1.2]
    show run x (bp g (tb tuiT k)) (run x (bp f (tb sgiT k)) (run x (bp g (tb tuT k))
      (cond (ev x f) (pa (tb sgT k) a) a))) < 5 ∧
      run x (bp g (tb tuiT k)) (run x (bp f (tb sgiT k)) (run x (bp g (tb tuT k))
      (cond (ev x f) (pa (tb sgT k) a) a))) = cond (ev x f && ev x g) (pa k a) a
    cases hf : ev x f <;> dsimp only [cond, and]
    · have i2 := bp_lt x g (tb tuT k) t.2.2.1 a ha
      rw [i2.2]
      cases hg : ev x g <;> dsimp only [cond, and]
      · have i3 := bp_lt x f (tb sgiT k) t.2.2.2.1 a ha
        rw [i3.2, hf]; dsimp only [cond]
        have i4 := bp_lt x g (tb tuiT k) t.2.2.2.2 a ha
        rw [i4.2, hg]; dsimp only [cond]
        exact ⟨ha, rfl⟩
      · have l2 := pa_lt (tb tuT k) t.2.2.1 a ha
        have i3 := bp_lt x f (tb sgiT k) t.2.2.2.1 _ l2
        rw [i3.2, hf]; dsimp only [cond]
        have i4 := bp_lt x g (tb tuiT k) t.2.2.2.2 _ l2
        rw [i4.2, hg]; dsimp only [cond]; rw [tu_ok k hk a ha]
        exact ⟨ha, rfl⟩
    · have i2 := bp_lt x g (tb tuT k) t.2.2.1 _ l1
      rw [i2.2]
      cases hg : ev x g <;> dsimp only [cond, and]
      · have i3 := bp_lt x f (tb sgiT k) t.2.2.2.1 _ l1
        rw [i3.2, hf]; dsimp only [cond]; rw [sg_ok k hk a ha]
        have i4 := bp_lt x g (tb tuiT k) t.2.2.2.2 a ha
        rw [i4.2, hg]; dsimp only [cond]
        exact ⟨ha, rfl⟩
      · have l2 := pa_lt (tb tuT k) t.2.2.1 _ l1
        have i3 := bp_lt x f (tb sgiT k) t.2.2.2.1 _ l2
        rw [i3.2, hf]; dsimp only [cond]
        have l3 := pa_lt (tb sgiT k) t.2.2.2.1 _ l2
        have i4 := bp_lt x g (tb tuiT k) t.2.2.2.2 _ l3
        rw [i4.2, hg]; dsimp only [cond]; rw [comm_ok k hk a ha]
        exact ⟨pa_lt k hk a ha, rfl⟩

/-- **bp_ok**: the program of f for five-cycle k maps a < 5 to pa k a when f x holds and fixes it otherwise. -/
theorem bp_ok (x : Nat → Bool) (f : Fm) (k : Nat) (hk : k < 25) (a : Nat) (ha : a < 5) :
    run x (bp f k) a = cond (ev x f) (pa k a) a := (bp_lt x f k hk a ha).2

/-- with target 1 (the cycle 0 -> 1 -> ... -> 4 -> 0), f x holds exactly when the program moves 0 to 1. -/
theorem bp_zero (x : Nat → Bool) (f : Fm) : run x (bp f 1) 0 = cond (ev x f) 1 0 :=
  bp_ok x f 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 23)) 0 (Nat.zero_lt_succ 4)

theorem len_app (P Q : List (Nat × Nat × Nat)) : (P ++ Q).length = P.length + Q.length := by
  induction P with
  | nil => exact (Nat.zero_add _).symm
  | cons p P ih => show (P ++ Q).length + 1 = P.length + 1 + Q.length; rw [ih, Nat.add_right_comm]

theorem four_pos : ∀ n, 0 < 4 ^ n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.mul_pos (four_pos n) (Nat.zero_lt_succ 3)

theorem pow4_le (a : Nat) : ∀ b, a ≤ b → 4 ^ a ≤ 4 ^ b
  | b, h => match Nat.le.dest h with
    | ⟨c, hc⟩ => by
      rw [← hc]
      clear hc h
      induction c with
      | zero => exact Nat.le_refl _
      | succ c ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 3))

/-- **bp_len**: the program of f has at most 4^(dep f) steps. -/
theorem bp_len : ∀ (f : Fm) (k : Nat), (bp f k).length ≤ 4 ^ dep f
  | .var _, _ => Nat.le_refl 1
  | .neg f, k => by
    show (bp f (tb ivT k) ++ [(0, k, k)]).length ≤ 4 ^ dep f * 4
    rw [len_app]
    refine Nat.le_trans (Nat.add_le_add (bp_len f _) (four_pos (dep f))) ?_
    generalize 4 ^ dep f = P
    exact Nat.le_trans (Nat.le_add_right (P + P) (P + P)) (Nat.le_of_eq (by lib_nat))
  | .and f g, k => by
    show (bp f (tb sgT k) ++ bp g (tb tuT k) ++ bp f (tb sgiT k) ++ bp g (tb tuiT k)).length
      ≤ 4 ^ mx (dep f) (dep g) * 4
    rw [len_app, len_app, len_app]
    have hf : ∀ k', (bp f k').length ≤ 4 ^ mx (dep f) (dep g) :=
      fun k' => Nat.le_trans (bp_len f k') (pow4_le _ _ (mx_l _ _))
    have hg : ∀ k', (bp g k').length ≤ 4 ^ mx (dep f) (dep g) :=
      fun k' => Nat.le_trans (bp_len g k') (pow4_le _ _ (mx_r _ _))
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hf _) (hg _)) (hf _)) (hg _)) ?_
    exact Nat.le_of_eq (by generalize 4 ^ mx (dep f) (dep g) = P; lib_nat)

end LibAccW5Barr

#print axioms LibAccW5Barr.ck2_ok
#print axioms LibAccW5Barr.pa_lt
#print axioms LibAccW5Barr.pa0
#print axioms LibAccW5Barr.tb25
#print axioms LibAccW5Barr.tb_lt
#print axioms LibAccW5Barr.iv_ok
#print axioms LibAccW5Barr.sg_ok
#print axioms LibAccW5Barr.tu_ok
#print axioms LibAccW5Barr.comm_ok
#print axioms LibAccW5Barr.mx_l
#print axioms LibAccW5Barr.mx_r
#print axioms LibAccW5Barr.run_app
#print axioms LibAccW5Barr.cond_lt
#print axioms LibAccW5Barr.bp_lt
#print axioms LibAccW5Barr.bp_ok
#print axioms LibAccW5Barr.bp_zero
#print axioms LibAccW5Barr.len_app
#print axioms LibAccW5Barr.four_pos
#print axioms LibAccW5Barr.pow4_le
#print axioms LibAccW5Barr.bp_len
