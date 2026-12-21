/-
  lib/acc/AccMajVote.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3b): the counting
  step of majority decoding. Every point x has V votes, a x of them for the table value f x and e x against it
  (a x + e x = V). A point is good when the table value has a strict majority (V < 2 a x). If the total number of
  votes against is at most D, then V times the number of bad points is at most 2 D (bad_count): with D = δ N V at
  most 2 δ N points are bad. A strict majority value is unique (maj_unique: two different values cannot both have
  more than half of the votes), so the majority decoding equals the table on every good point.
    sumN, cntB, bad_le, bad_count, cntV, cntV_split, maj_unique
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMultiLine

namespace LibAccMajVote

def sumN {X : Type} (e : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => e x + sumN e xs

/-- Number of points where the test c is true. -/
def cntB {X : Type} (c : X → Bool) : List X → Nat
  | [] => 0
  | x :: xs => (match c x with | true => 1 | false => 0) + cntB c xs

theorem bad_le (V a e : Nat) (hae : a + e = V) (hb : (Nat.blt V (2 * a)) = false) : V ≤ 2 * e := by
  have h2 : 2 * a ≤ V := by
    cases Nat.lt_or_ge V (2 * a) with
    | inl h =>
      have ht : Nat.ble (V + 1) (2 * a) = true := Nat.ble_eq_true_of_le h
      have hb' : Nat.ble (V + 1) (2 * a) = false := hb
      rw [ht] at hb'; exact nomatch hb'
    | inr h => exact h
  subst hae
  have h3 : a + a ≤ a + e := by
    have e2 : 2 * a = a + a := by lib_nat
    rw [← e2]; exact h2
  have h4 : a ≤ e := LibAccNegGap.le_cancel_r a e a (by
    have e3 : a + e = e + a := Nat.add_comm a e
    rw [e3] at h3; exact h3)
  have e4 : 2 * e = e + e := by lib_nat
  rw [e4]
  exact Nat.add_le_add_right h4 e

/-- **Bad points are few.** -/
theorem bad_count {X : Type} (V : Nat) (a e : X → Nat) :
    ∀ xs : List X, (∀ x, x ∈ xs → a x + e x = V) →
      V * cntB (fun x => !(Nat.blt V (2 * a x))) xs ≤ 2 * sumN e xs
  | [], _ => by show V * 0 ≤ 2 * 0; rw [Nat.mul_zero]; exact Nat.le_refl 0
  | x :: xs, h => by
    have ih := bad_count V a e xs (fun y hy => h y (List.Mem.tail _ hy))
    show V * ((match !(Nat.blt V (2 * a x)) with | true => 1 | false => 0) +
      cntB (fun x => !(Nat.blt V (2 * a x))) xs) ≤ 2 * (e x + sumN e xs)
    have e1 : ∀ c s : Nat, V * (c + s) = V * c + V * s := fun c s => by lib_nat
    have e2 : 2 * (e x + sumN e xs) = 2 * e x + 2 * sumN e xs := by lib_nat
    rw [e1, e2]
    apply Nat.add_le_add _ ih
    cases hb : Nat.blt V (2 * a x) with
    | true => show V * 0 ≤ 2 * e x; rw [Nat.mul_zero]; exact Nat.zero_le _
    | false =>
      show V * 1 ≤ 2 * e x
      rw [Nat.mul_one]
      exact bad_le V (a x) (e x) (h x (List.Mem.head _)) hb

/-- Number of votes equal to v. -/
def cntV {R : Type} [DecidableEq R] (v : R) : List R → Nat
  | [] => 0
  | w :: ws => (match decEq w v with | isTrue _ => 1 | isFalse _ => 0) + cntV v ws

theorem cntV_split {R : Type} [DecidableEq R] (v w : R) (hne : v ≠ w) :
    ∀ ws : List R, cntV v ws + cntV w ws ≤ ws.length
  | [] => Nat.le_refl 0
  | u :: ws => by
    have ih := cntV_split v w hne ws
    show (match decEq u v with | isTrue _ => 1 | isFalse _ => 0) + cntV v ws +
      ((match decEq u w with | isTrue _ => 1 | isFalse _ => 0) + cntV w ws) ≤ ws.length + 1
    cases decEq u v with
    | isTrue huv =>
      cases decEq u w with
      | isTrue huw => exact absurd (huv.symm.trans huw) hne
      | isFalse _ =>
        show 1 + cntV v ws + (0 + cntV w ws) ≤ ws.length + 1
        have e : 1 + cntV v ws + (0 + cntV w ws) = cntV v ws + cntV w ws + 1 := by lib_nat
        rw [e]; exact Nat.succ_le_succ ih
    | isFalse _ =>
      cases decEq u w with
      | isTrue _ =>
        show 0 + cntV v ws + (1 + cntV w ws) ≤ ws.length + 1
        have e : 0 + cntV v ws + (1 + cntV w ws) = cntV v ws + cntV w ws + 1 := by lib_nat
        rw [e]; exact Nat.succ_le_succ ih
      | isFalse _ =>
        show 0 + cntV v ws + (0 + cntV w ws) ≤ ws.length + 1
        have e : 0 + cntV v ws + (0 + cntV w ws) = cntV v ws + cntV w ws := by lib_nat
        rw [e]; exact Nat.le_succ_of_le ih

/-- **A strict majority value is unique.** -/
theorem maj_unique {R : Type} [DecidableEq R] (v w : R) (ws : List R) (hv : ws.length < 2 * cntV v ws)
    (hw : ws.length < 2 * cntV w ws) : v = w :=
  match decEq v w with
  | isTrue h => h
  | isFalse hne => by
    have h := cntV_split v w hne ws
    have h2 : 2 * ws.length + 2 ≤ 2 * cntV v ws + 2 * cntV w ws := by
      have e : 2 * ws.length + 2 = (ws.length + 1) + (ws.length + 1) := by lib_nat
      rw [e]; exact Nat.add_le_add hv hw
    have h3 : 2 * cntV v ws + 2 * cntV w ws ≤ 2 * ws.length := by
      have e : 2 * cntV v ws + 2 * cntV w ws = 2 * (cntV v ws + cntV w ws) := by lib_nat
      rw [e]; exact Nat.mul_le_mul_left 2 h
    exact absurd (Nat.le_trans h2 h3) (Nat.not_succ_le_self _ ∘ fun h4 => Nat.le_trans (Nat.le_succ _) h4)

end LibAccMajVote

#print axioms LibAccMajVote.bad_le
#print axioms LibAccMajVote.bad_count
#print axioms LibAccMajVote.cntV_split
#print axioms LibAccMajVote.maj_unique
