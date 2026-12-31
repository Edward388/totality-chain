/-
  T185 (Fagin: NP = ESO), part 7. found/Fg7 — digit lists in base n (most
  significant first): the value num, the lexicographic successor incL, and
  the enumeration of all d-digit lists: the k-th list has value k.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg6

namespace Found

namespace Fg

open Gt

variable (n : Nat)

def DigitsLt : List Nat → Prop
  | [] => True
  | x :: l => x < n ∧ DigitsLt l

def num : List Nat → Nat
  | [] => 0
  | a :: as => a * n ^ lenG as + num as

theorem len_replG {X : Type} (x : X) : (d : Nat) → lenG (replG x d) = d
  | 0 => rfl
  | d + 1 => congrArg (· + 1) (len_replG x d)

theorem num_zero : (d : Nat) → num n (replG 0 d) = 0
  | 0 => rfl
  | d + 1 => by
    show 0 * n ^ lenG (replG 0 d) + num n (replG 0 d) = 0
    rw [Nat.zero_mul, Nat.zero_add, num_zero d]

theorem num_lt : (l : List Nat) → DigitsLt n l → num n l < n ^ lenG l
  | [], _ => by
      show 0 < n ^ 0
      rw [Nat.pow_zero]; exact Nat.zero_lt_one
  | a :: as, ⟨ha, hs⟩ => by
    show a * n ^ lenG as + num n as < n ^ (lenG as + 1)
    have h1 : a * n ^ lenG as + num n as < a * n ^ lenG as + n ^ lenG as := Nat.add_lt_add_left (num_lt as hs) _
    have h2 : a * n ^ lenG as + n ^ lenG as = (a + 1) * n ^ lenG as := (Nat.succ_mul a _).symm
    have h3 : (a + 1) * n ^ lenG as ≤ n * n ^ lenG as := Nat.mul_le_mul_right _ ha
    rw [Nat.pow_succ, Nat.mul_comm (n ^ lenG as) n]
    exact Nat.lt_of_lt_of_le h1 (h2 ▸ h3)

theorem num_max (hn : 1 ≤ n) : (l : List Nat) → AllMaxL n l → num n l + 1 = n ^ lenG l
  | [], _ => by show 0 + 1 = n ^ 0; rw [Nat.pow_zero]
  | a :: as, ⟨ha, hs⟩ => by
    show a * n ^ lenG as + num n as + 1 = n ^ (lenG as + 1)
    rw [Nat.add_assoc, num_max hn as hs, ← Nat.succ_mul]
    show (a + 1) * n ^ lenG as = n ^ (lenG as + 1)
    rw [ha, Nat.pow_succ, Nat.mul_comm]

theorem incL_cons_max {a : Nat} {as : List Nat} (h : AllMaxL n as) :
    incL n (a :: as) = (a + 1) :: replG 0 (lenG as) := by
  show incStep n a as (incL n as) = _
  unfold incStep
  match decAllMax n as with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem incL_cons_nmax {a : Nat} {as : List Nat} (h : ¬ AllMaxL n as) :
    incL n (a :: as) = a :: incL n as := by
  show incStep n a as (incL n as) = _
  unfold incStep
  match decAllMax n as with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem incL_len : (l : List Nat) → lenG (incL n l) = lenG l
  | [] => rfl
  | a :: as => match decAllMax n as with
    | isTrue h => by rw [incL_cons_max n h]; show lenG (replG 0 (lenG as)) + 1 = lenG as + 1; rw [len_replG]
    | isFalse h => by rw [incL_cons_nmax n h]; show lenG (incL n as) + 1 = lenG as + 1; rw [incL_len as]

theorem digits_zero (hn : 1 ≤ n) : (d : Nat) → DigitsLt n (replG 0 d)
  | 0 => trivial
  | d + 1 => ⟨hn, digits_zero hn d⟩

theorem inc_spec (hn : 1 ≤ n) : (l : List Nat) → DigitsLt n l → ¬ AllMaxL n l →
    DigitsLt n (incL n l) ∧ num n (incL n l) = num n l + 1
  | [], _, h => (h trivial).elim
  | a :: as, ⟨ha, hs⟩, hm => match decAllMax n as with
    | isTrue h => by
      rw [incL_cons_max n h]
      have ha' : a + 1 < n := Nat.lt_of_le_of_ne ha (fun e => hm ⟨e, h⟩)
      refine ⟨⟨ha', digits_zero n hn _⟩, ?_⟩
      show (a + 1) * n ^ lenG (replG 0 (lenG as)) + num n (replG 0 (lenG as)) = a * n ^ lenG as + num n as + 1
      rw [len_replG, num_zero, Nat.add_zero, Nat.add_assoc, num_max n hn as h, Nat.succ_mul]
    | isFalse h => by
      rw [incL_cons_nmax n h]
      have r := inc_spec hn as hs h
      refine ⟨⟨ha, r.1⟩, ?_⟩
      show a * n ^ lenG (incL n as) + num n (incL n as) = a * n ^ lenG as + num n as + 1
      rw [incL_len, r.2, Nat.add_assoc]

theorem iter_spec (hn : 1 ≤ n) (d : Nat) : (k : Nat) → k < n ^ d →
    DigitsLt n (iterL n d k) ∧ num n (iterL n d k) = k ∧ lenG (iterL n d k) = d
  | 0, _ => ⟨digits_zero n hn d, num_zero n d, len_replG 0 d⟩
  | k + 1, hk => by
    have ih := iter_spec hn d k (Nat.lt_of_succ_lt hk)
    have hnm : ¬ AllMaxL n (iterL n d k) := fun hm => by
      have e := num_max n hn _ hm
      rw [ih.2.1, ih.2.2] at e
      rw [e] at hk
      exact Nat.lt_irrefl _ hk
    have r := inc_spec n hn _ ih.1 hnm
    exact ⟨r.1, by show num n (incL n (iterL n d k)) = k + 1; rw [r.2, ih.2.1],
      by show lenG (incL n (iterL n d k)) = d; rw [incL_len, ih.2.2]⟩

end Fg

end Found

#print axioms Found.Fg.num_lt
#print axioms Found.Fg.num_max
#print axioms Found.Fg.inc_spec
#print axioms Found.Fg.iter_spec
#print axioms Found.Fg.len_replG
#print axioms Found.Fg.num_zero
#print axioms Found.Fg.incL_cons_max
#print axioms Found.Fg.incL_cons_nmax
#print axioms Found.Fg.incL_len
#print axioms Found.Fg.digits_zero
