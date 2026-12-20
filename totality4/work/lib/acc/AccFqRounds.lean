/-
  lib/acc/AccFqRounds.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): t independent rounds.
  Seeds of one OR approximation are t-tuples of field pairs. The tuples are an explicit list tupL L t (all t-lists over
  L), of length |L|^t, and the number of tuples on which every round fails is exactly (number of failing pairs)^t
  (cnt_tup). The pairs are the explicit product list prodL els els, and the pair count is the sum over x of the
  filtered y-lists of AccFqFail.short_fail (sum_prod).
    sumS_app, sumS_map, sumS_mul    sums over lists
    tupL, len_tup                   all t-lists over L, |L|^t of them
    allB, cnt_tup                   #{τ : every entry fails} = (#{p : p fails})^t
    prodL, sum_prod                 pairs (x, y) ∈ els × els, Σ_x #filt = #{pairs failing}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqFail

namespace LibAccFqRounds
open LibDist LibAccSmallBias LibAccTopMaj LibAccMultilin

variable {A : Type}

theorem sumS_app (S : A → Nat) : ∀ l m : List A, sumS S (l ++ m) = sumS S l + sumS S m
  | [], m => by show sumS S m = 0 + sumS S m; rw [Nat.zero_add]
  | a :: l, m => by
    show S a + sumS S (l ++ m) = S a + sumS S l + sumS S m
    rw [sumS_app S l m, Nat.add_assoc]

def mapL {B : Type} (f : A → B) : List A → List B
  | [] => []
  | a :: l => f a :: mapL f l

def bindL {B : Type} (f : A → List B) : List A → List B
  | [] => []
  | a :: l => f a ++ bindL f l

theorem sumS_map {B : Type} (S : B → Nat) (f : A → B) : ∀ l : List A, sumS S (mapL f l) = sumS (fun a => S (f a)) l
  | [] => rfl
  | a :: l => by show S (f a) + sumS S (mapL f l) = S (f a) + _; rw [sumS_map S f l]

theorem sumS_bind {B : Type} (S : B → Nat) (f : A → List B) :
    ∀ l : List A, sumS S (bindL f l) = sumS (fun a => sumS S (f a)) l
  | [] => rfl
  | a :: l => by show sumS S (f a ++ bindL f l) = _ + _; rw [sumS_app, sumS_bind S f l]

theorem sumS_mul (S : A → Nat) (c : Nat) : ∀ l : List A, sumS (fun a => S a * c) l = sumS S l * c
  | [] => by show 0 = 0 * c; rw [Nat.zero_mul]
  | a :: l => by
    show S a * c + sumS (fun a => S a * c) l = (S a + sumS S l) * c
    rw [sumS_mul S c l]; generalize S a = u; generalize sumS S l = w; lib_nat

theorem sumS_congr {B : Type} {S T : B → Nat} (h : ∀ b, S b = T b) : ∀ l : List B, sumS S l = sumS T l
  | [] => rfl
  | b :: l => by show S b + sumS S l = T b + sumS T l; rw [h b, sumS_congr h l]

/-- all t-lists over L. -/
def tupL (L : List A) : Nat → List (List A)
  | 0 => [[]]
  | t + 1 => bindL (fun a => mapL (fun τ => a :: τ) (tupL L t)) L

/-- every entry fails. -/
def allB (fl : A → Bool) : List A → Bool
  | [] => true
  | a :: τ => fl a && allB fl τ

theorem bv_and (a b : Bool) : bv (a && b) = bv b * bv a := by cases a <;> cases b <;> rfl

/-- **Independent rounds multiply.** -/
theorem cnt_tup (L : List A) (fl : A → Bool) : ∀ t, sumS (fun τ => bv (allB fl τ)) (tupL L t) = sumS (fun a => bv (fl a)) L ^ t
  | 0 => rfl
  | t + 1 => by
    show sumS (fun τ => bv (allB fl τ)) (bindL (fun a => mapL (fun τ => a :: τ) (tupL L t)) L) = _ ^ t * _
    rw [sumS_bind]
    have e : ∀ a, sumS (fun τ => bv (allB fl τ)) (mapL (fun τ => a :: τ) (tupL L t)) =
        bv (fl a) * sumS (fun a => bv (fl a)) L ^ t := fun a => by
      rw [sumS_map]
      show sumS (fun τ => bv (fl a && allB fl τ)) (tupL L t) = _
      have e2 : sumS (fun τ => bv (fl a && allB fl τ)) (tupL L t) = sumS (fun τ => bv (allB fl τ) * bv (fl a)) (tupL L t) :=
        sumS_congr (fun τ => bv_and (fl a) (allB fl τ)) _
      rw [e2, sumS_mul, cnt_tup L fl t, Nat.mul_comm]
    rw [sumS_congr e, sumS_mul (fun a => bv (fl a))]
    rw [Nat.mul_comm]

theorem allB_true : ∀ τ : List A, allB (fun _ => true) τ = true
  | [] => rfl
  | _ :: τ => by show (true && allB (fun _ => true) τ) = true; rw [allB_true τ]; rfl

/-- **Number of tuples.** -/
theorem len_tup (L : List A) (t : Nat) : sumS (fun _ => 1) (tupL L t) = sumS (fun _ => 1) L ^ t := by
  have h := cnt_tup L (fun _ => true) t
  rw [sumS_congr (fun τ => show bv (allB (fun _ => true) τ) = 1 by rw [allB_true]; rfl)] at h
  exact h

/-- pairs (x, y) with x ∈ xs, y ∈ ys. -/
def prodL {B : Type} (xs : List A) (ys : List B) : List (A × B) := bindL (fun x => mapL (fun y => (x, y)) ys) xs

theorem len_filt_sum (p : A → Bool) : ∀ l : List A, (filt p l).length = sumS (fun a => bv (p a)) l
  | [] => rfl
  | a :: l => by
    show (cond (p a) (a :: filt p l) (filt p l)).length = bv (p a) + sumS (fun a => bv (p a)) l
    rw [← len_filt_sum p l]
    cases p a with
    | true => show (filt p l).length + 1 = 1 + (filt p l).length; rw [Nat.add_comm]
    | false => show (filt p l).length = 0 + (filt p l).length; rw [Nat.zero_add]

/-- **Pairs as a double sum.** -/
theorem sum_prod {B : Type} (fl : A → B → Bool) (xs : List A) (ys : List B) :
    sumS (fun pr => bv (fl pr.1 pr.2)) (prodL xs ys) = sumS (fun x => (filt (fl x) ys).length) xs := by
  unfold prodL
  rw [sumS_bind]
  exact sumS_congr (fun x => by rw [sumS_map, len_filt_sum]) xs

end LibAccFqRounds

#print axioms LibAccFqRounds.sumS_app
#print axioms LibAccFqRounds.sumS_map
#print axioms LibAccFqRounds.sumS_bind
#print axioms LibAccFqRounds.sumS_mul
#print axioms LibAccFqRounds.bv_and
#print axioms LibAccFqRounds.sumS_congr
#print axioms LibAccFqRounds.cnt_tup
#print axioms LibAccFqRounds.allB_true
#print axioms LibAccFqRounds.len_tup
#print axioms LibAccFqRounds.len_filt_sum
#print axioms LibAccFqRounds.sum_prod
