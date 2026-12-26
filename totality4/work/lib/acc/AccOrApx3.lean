/-
  lib/acc/AccOrApx3.lean — T46 shared library (round 1456): the averaging step of the F_3 approximation of OR.
  A t-tuple Rs of subsets of [n] defines the approximator "some R in Rs has dot R x /= 0 mod 3"; it agrees with
  OR_n except on the nonzero x with dot R x = 0 for every R in Rs (allZ Rs x). For a fixed nonzero x the number of
  bad tuples is (N z0 x)^t (B_pow), so 2^t * (bad tuples) <= (2^n)^t by AccSubsetSum3.N0_half. Summing over x and
  swapping the two finite sums, some tuple has 2^t * (number of nonzero x where it errs) <= 2^n - 1 (apx_exists).
    sumL, ind, sumL_swap, exists_le      finite sums over lists, averaging
    tuples, len_tuples, allZ, Bn, B_pow, B_bound
    errs, apx_exists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubsetSum3

namespace LibAccOrApx3
open LibAccAnf LibAccAnf3 LibAccAnfOr LibAccAnfMod3 LibAccSubsetSum3

def sumL {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: A => f a + sumL f A

def ind (b : Bool) : Nat := match b with | true => 1 | false => 0

theorem sumL_app {α : Type} (f : α → Nat) : ∀ A B : List α, sumL f (A ++ B) = sumL f A + sumL f B
  | [], B => (Nat.zero_add _).symm
  | a :: A, B => by
    show f a + sumL f (A ++ B) = f a + sumL f A + sumL f B
    rw [sumL_app f A B, Nat.add_assoc]

theorem sumL_add {α : Type} (f g : α → Nat) : ∀ A : List α, sumL (fun a => f a + g a) A = sumL f A + sumL g A
  | [] => rfl
  | a :: A => by
    show f a + g a + sumL (fun a => f a + g a) A = f a + sumL f A + (g a + sumL g A)
    rw [sumL_add f g A]
    generalize f a = p; generalize g a = q; generalize sumL f A = r; generalize sumL g A = s
    lib_nat

theorem sumL_congr {α : Type} (f g : α → Nat) (e : ∀ a, f a = g a) : ∀ A : List α, sumL f A = sumL g A
  | [] => rfl
  | a :: A => by show f a + sumL f A = g a + sumL g A; rw [e a, sumL_congr f g e A]

theorem sumL_zero {α : Type} : ∀ A : List α, sumL (fun _ => 0) A = 0
  | [] => rfl
  | _ :: A => by show 0 + sumL (fun _ => 0) A = 0; rw [sumL_zero A]

theorem sumL_swap {α β : Type} (h : α → β → Nat) (B : List β) : ∀ A : List α,
    sumL (fun a => sumL (fun b => h a b) B) A = sumL (fun b => sumL (fun a => h a b) A) B
  | [] => (sumL_zero B).symm
  | a :: A => by
    show sumL (fun b => h a b) B + sumL (fun a => sumL (fun b => h a b) B) A = _
    rw [sumL_swap h B A, ← sumL_add]
    rfl

theorem sumL_mulc {α : Type} (f : α → Nat) (k : Nat) : ∀ A : List α, sumL (fun a => f a * k) A = sumL f A * k
  | [] => (Nat.zero_mul k).symm
  | a :: A => by
    show f a * k + sumL (fun a => f a * k) A = (f a + sumL f A) * k
    rw [sumL_mulc f k A]
    generalize f a = p; generalize sumL f A = q
    lib_nat

theorem sumL_le {α : Type} (f : α → Nat) (c : Nat) (hf : ∀ a, c * f a ≤ 1) :
    ∀ A : List α, c * sumL f A ≤ A.length := fun A => by
  induction A with
  | nil => exact Nat.le_refl 0
  | cons a A ih =>
    show c * (f a + sumL f A) ≤ A.length + 1
    have e : c * (f a + sumL f A) = c * f a + c * sumL f A := by
      generalize f a = p; generalize sumL f A = q; lib_nat
    rw [e, Nat.add_comm A.length 1]
    exact Nat.add_le_add (hf a) ih

theorem add_cancel_le : ∀ a s r : Nat, a + s ≤ a + r → s ≤ r
  | 0, s, r, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, s, r, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_cancel_le a s r (Nat.le_of_succ_le_succ h)

theorem pos_pow (b : Nat) (hb : 0 < b) : ∀ t, 0 < b ^ t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (pos_pow b hb t) hb

/-- averaging: if the sum is at most |A| * c then some element is at most c. -/
theorem exists_le {α : Type} (g : α → Nat) (c : Nat) : ∀ A : List α, A ≠ [] → sumL g A ≤ A.length * c →
    Exists fun a => a ∈ A ∧ g a ≤ c
  | [], h, _ => absurd rfl h
  | a :: A, _, hs => by
    cases Nat.lt_or_ge c (g a) with
    | inr h => exact ⟨a, List.Mem.head A, h⟩
    | inl h =>
      have hA : A ≠ [] := fun e => by
        rw [e] at hs
        have : g a + 0 ≤ 1 * c := hs
        rw [Nat.add_zero] at this
        have e1 : 1 * c = c := by lib_nat
        rw [e1] at this
        exact absurd this (Nat.not_le_of_gt h)
      have hs' : sumL g A ≤ A.length * c := by
        have e2 : (A.length + 1) * c = c + A.length * c := by generalize A.length = m; lib_nat
        have e : g a + sumL g A ≤ c + A.length * c := by
          have : g a + sumL g A ≤ (A.length + 1) * c := hs
          rw [e2] at this; exact this
        exact add_cancel_le c _ _ (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h) _) e)
      obtain ⟨b, hb, hb'⟩ := exists_le g c A hA hs'
      exact ⟨b, List.Mem.tail a hb, hb'⟩

def consAll (R : List Bool) : List (List (List Bool)) → List (List (List Bool))
  | [] => []
  | Rs :: T => (R :: Rs) :: consAll R T

def flat (T : List (List (List Bool))) : List (List Bool) → List (List (List Bool))
  | [] => []
  | R :: A => consAll R T ++ flat T A

def tuples (n : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | t + 1 => flat (tuples n t) (allV n)

theorem len_consAll (R : List Bool) : ∀ T, (consAll R T).length = T.length
  | [] => rfl
  | _ :: T => congrArg Nat.succ (len_consAll R T)

theorem lenL_app : ∀ A B : List (List (List Bool)), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [lenL_app A B, Nat.succ_add]

theorem len_flat (T : List (List (List Bool))) : ∀ A : List (List Bool), (flat T A).length = A.length * T.length
  | [] => (Nat.zero_mul _).symm
  | R :: A => by
    show (consAll R T ++ flat T A).length = (A.length + 1) * T.length
    rw [lenL_app, len_consAll, len_flat T A, Nat.succ_mul, Nat.add_comm]

theorem len_tuples (n : Nat) : ∀ t, (tuples n t).length = (2 ^ n) ^ t
  | 0 => rfl
  | t + 1 => by
    show (flat (tuples n t) (allV n)).length = (2 ^ n) ^ t * 2 ^ n
    rw [len_flat, len_tuples n t, len_allV, Nat.mul_comm]

theorem sumL_consAll (f : List (List Bool) → Nat) (R : List Bool) : ∀ T,
    sumL f (consAll R T) = sumL (fun Rs => f (R :: Rs)) T
  | [] => rfl
  | Rs :: T => by show f (R :: Rs) + sumL f (consAll R T) = _; rw [sumL_consAll f R T]; rfl

theorem sumL_flat (f : List (List Bool) → Nat) (T : List (List (List Bool))) : ∀ A : List (List Bool),
    sumL f (flat T A) = sumL (fun R => sumL (fun Rs => f (R :: Rs)) T) A
  | [] => rfl
  | R :: A => by
    show sumL f (consAll R T ++ flat T A) = _
    rw [sumL_app, sumL_consAll, sumL_flat f T A]; rfl

def allZ : List (List Bool) → List Bool → Bool
  | [], _ => true
  | R :: Rs, x => eq3 (dot R x) .z0 && allZ Rs x

def Bn (n : Nat) (x : List Bool) (t : Nat) : Nat := sumL (fun Rs => ind (allZ Rs x)) (tuples n t)

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> rfl

theorem sumL_cnt (f : List Bool → Bool) : ∀ A : List (List Bool), sumL (fun a => ind (f a)) A = cntL f A
  | [] => rfl
  | a :: A => by
    show ind (f a) + _ = _ + cntL f A
    rw [sumL_cnt f A]; rfl

/-- the bad tuples for one x: (N z0 x)^t. -/
theorem B_pow (x : List Bool) : ∀ t, Bn x.length x t = N .z0 x ^ t
  | 0 => rfl
  | t + 1 => by
    show sumL (fun Rs => ind (allZ Rs x)) (flat (tuples x.length t) (allV x.length)) = N .z0 x ^ t * N .z0 x
    rw [sumL_flat]
    rw [sumL_congr (fun R => sumL (fun Rs => ind (allZ (R :: Rs) x)) (tuples x.length t))
      (fun R => ind (eq3 (dot R x) .z0) * Bn x.length x t) (fun R => by
        show sumL (fun Rs => ind (eq3 (dot R x) .z0 && allZ Rs x)) _ = _
        rw [sumL_congr _ (fun Rs => ind (allZ Rs x) * ind (eq3 (dot R x) .z0)) (fun Rs => by rw [ind_and, Nat.mul_comm]),
          sumL_mulc, Nat.mul_comm]; rfl) (allV x.length)]
    rw [sumL_mulc, sumL_cnt, B_pow x t, Nat.mul_comm]
    rfl

theorem pow_bound (a b : Nat) (h : a + a ≤ b) : ∀ t, 2 ^ t * a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => by
    show 2 ^ t * 2 * (a ^ t * a) ≤ b ^ t * b
    have e : 2 ^ t * 2 * (a ^ t * a) = 2 ^ t * a ^ t * (a + a) := by
      generalize 2 ^ t = p; generalize a ^ t = q
      lib_nat
    rw [e]
    exact Nat.mul_le_mul (pow_bound a b h t) h

/-- **for a nonzero x: 2^t * (bad tuples) <= (2^n)^t.** -/
theorem B_bound (x : List Bool) (hx : orL x = true) (t : Nat) : 2 ^ t * Bn x.length x t ≤ (2 ^ x.length) ^ t := by
  rw [B_pow]; exact pow_bound _ _ (N0_half x hx) t

/-- number of nonzero inputs where the tuple errs. -/
def errs (n : Nat) (Rs : List (List Bool)) : Nat := sumL (fun x => ind (allZ Rs x)) (nzV n)

theorem tuples_ne (n : Nat) (t : Nat) : tuples n t ≠ [] := fun e => by
  have h := len_tuples n t
  rw [e] at h
  exact absurd h (Nat.ne_of_lt (pos_pow _ (pos_pow 2 (Nat.succ_pos 1) n) t))

/-- **some t-tuple errs on at most (2^n - 1) / 2^t nonzero inputs.** -/
theorem apx_exists (n t : Nat) : Exists fun Rs => Rs ∈ tuples n t ∧ 2 ^ t * errs n Rs ≤ (nzV n).length := by
  have hsum : sumL (fun Rs => 2 ^ t * errs n Rs) (tuples n t) ≤ (tuples n t).length * (nzV n).length := by
    have e1 : sumL (fun Rs => 2 ^ t * errs n Rs) (tuples n t) = sumL (fun Rs => errs n Rs * 2 ^ t) (tuples n t) :=
      sumL_congr _ _ (fun Rs => Nat.mul_comm _ _) _
    rw [e1, sumL_mulc]
    show sumL (fun Rs => sumL (fun x => ind (allZ Rs x)) (nzV n)) (tuples n t) * 2 ^ t ≤ _
    rw [sumL_swap, Nat.mul_comm]
    have hb : ∀ x, x ∈ nzV n → 2 ^ t * sumL (fun Rs => ind (allZ Rs x)) (tuples n t) ≤ (tuples n t).length := by
      intro x hx
      have p := nz_prop n x hx
      have hb := B_bound x p.2 t
      rw [p.1] at hb
      rw [len_tuples]; exact hb
    have gen : ∀ X : List (List Bool), (∀ x, x ∈ X → 2 ^ t * sumL (fun Rs => ind (allZ Rs x)) (tuples n t) ≤ (tuples n t).length) →
        2 ^ t * sumL (fun x => sumL (fun Rs => ind (allZ Rs x)) (tuples n t)) X ≤ (tuples n t).length * X.length := by
      intro X
      induction X with
      | nil => intro _; exact Nat.zero_le _
      | cons y X ih =>
        intro hX
        show 2 ^ t * (sumL (fun Rs => ind (allZ Rs y)) (tuples n t) + sumL (fun x => sumL (fun Rs => ind (allZ Rs x)) (tuples n t)) X) ≤ (tuples n t).length * (X.length + 1)
        have e : ∀ p q r : Nat, 2 ^ t * (p + q) = 2 ^ t * p + 2 ^ t * q := fun p q r => by generalize 2 ^ t = w; lib_nat
        have e' : (tuples n t).length * (X.length + 1) = (tuples n t).length + (tuples n t).length * X.length := by
          generalize (tuples n t).length = w; generalize X.length = m; lib_nat
        rw [e _ _ 0, e']
        exact Nat.add_le_add (hX y (List.Mem.head X)) (ih (fun x hx => hX x (List.Mem.tail y hx)))
    exact gen (nzV n) hb
  exact exists_le _ _ (tuples n t) (tuples_ne n t) hsum

end LibAccOrApx3

#print axioms LibAccOrApx3.sumL_app
#print axioms LibAccOrApx3.sumL_add
#print axioms LibAccOrApx3.sumL_congr
#print axioms LibAccOrApx3.sumL_zero
#print axioms LibAccOrApx3.sumL_swap
#print axioms LibAccOrApx3.sumL_mulc
#print axioms LibAccOrApx3.sumL_le
#print axioms LibAccOrApx3.exists_le
#print axioms LibAccOrApx3.len_consAll
#print axioms LibAccOrApx3.lenL_app
#print axioms LibAccOrApx3.len_flat
#print axioms LibAccOrApx3.len_tuples
#print axioms LibAccOrApx3.sumL_consAll
#print axioms LibAccOrApx3.sumL_flat
#print axioms LibAccOrApx3.ind_and
#print axioms LibAccOrApx3.sumL_cnt
#print axioms LibAccOrApx3.B_pow
#print axioms LibAccOrApx3.pow_bound
#print axioms LibAccOrApx3.B_bound
#print axioms LibAccOrApx3.tuples_ne
#print axioms LibAccOrApx3.apx_exists
#print axioms LibAccOrApx3.add_cancel_le
#print axioms LibAccOrApx3.pos_pow
