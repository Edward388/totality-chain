/-
  lib/acc/AccSymSwitch.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 93: the switch count of
  the symmetric output function h of a SYM∘AND. sw h a l counts the i in [a, a+l) with h i ≠ h (i+1). Sign-rank
  arguments (Forster) need h with few switches (h a Boolean combination of few thresholds), but the h produced by the
  ACC0 → SYM∘AND conversion is periodic. A non-constant h of period m switches at least once per period:
      sw h 0 (m·k) ≥ k                                                                            (sw_periodic)
  so on [0, s] it has at least s/m switches — the switch-count measure meets the periodicity wall (new index row W25).
    ind, sw, sw_add, tri, sw_window, per_shift, sw_periodic
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibAccSymSwitch

def ind : Bool → Nat
  | true => 1
  | false => 0

/-- number of switches of h in [a, a + l). -/
def sw (h : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => sw h a l + ind (xor (h (a + l)) (h (a + l + 1)))

theorem sw_add (h : Nat → Bool) (a l1 : Nat) : ∀ l2, sw h a (l1 + l2) = sw h a l1 + sw h (a + l1) l2
  | 0 => rfl
  | l2 + 1 => by
    show sw h a (l1 + l2) + ind (xor (h (a + (l1 + l2))) (h (a + (l1 + l2) + 1))) =
      sw h a l1 + (sw h (a + l1) l2 + ind (xor (h (a + l1 + l2)) (h (a + l1 + l2 + 1))))
    have e : a + (l1 + l2) = a + l1 + l2 := (Nat.add_assoc a l1 l2).symm
    rw [sw_add h a l1 l2, e, Nat.add_assoc (sw h a l1)]

theorem tri : ∀ x y z : Bool, x ≠ z → x ≠ y ∨ xor y z = true
  | false, false, false, h => absurd rfl h
  | false, false, true, _ => Or.inr rfl
  | false, true, _, _ => Or.inl (fun e => Bool.noConfusion e)
  | true, false, _, _ => Or.inl (fun e => Bool.noConfusion e)
  | true, true, false, _ => Or.inr rfl
  | true, true, true, h => absurd rfl h

/-- **A change of value inside a window forces a switch in it.** -/
theorem sw_window (h : Nat → Bool) : ∀ d a, h a ≠ h (a + d) → 1 ≤ sw h a d
  | 0, _, hne => absurd rfl hne
  | d + 1, a, hne =>
    match tri (h a) (h (a + d)) (h (a + d + 1)) hne with
    | Or.inl h1 => Nat.le_trans (sw_window h d a h1) (Nat.le_add_right _ _)
    | Or.inr h2 => by
      show 1 ≤ sw h a d + ind (xor (h (a + d)) (h (a + d + 1)))
      rw [h2]
      exact Nat.le_add_left 1 _

theorem per_shift (h : Nat → Bool) (m : Nat) (hp : ∀ i, h (i + m) = h i) (x : Nat) : ∀ j, h (x + m * j) = h x
  | 0 => rfl
  | j + 1 => by
    have e : x + m * (j + 1) = x + m * j + m := (Nat.add_assoc x (m * j) m).symm
    rw [e, hp]
    exact per_shift h m hp x j

/-- **A non-constant periodic h switches at least once per period.** -/
theorem sw_periodic (h : Nat → Bool) (a d e : Nat) (hp : ∀ i, h (i + (a + d + e)) = h i) (hne : h a ≠ h (a + d)) :
    ∀ k, k ≤ sw h 0 ((a + d + e) * k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have ih := sw_periodic h a d e hp hne k
    show k + 1 ≤ sw h 0 ((a + d + e) * k + (a + d + e))
    rw [sw_add, sw_add h (0 + (a + d + e) * k) (a + d) e, sw_add h (0 + (a + d + e) * k) a d]
    have e1 : 0 + (a + d + e) * k + a = a + (a + d + e) * k := by generalize (a + d + e) * k = y; lib_nat
    have e2 : a + (a + d + e) * k + d = a + d + (a + d + e) * k := by generalize (a + d + e) * k = y; lib_nat
    have hw : 1 ≤ sw h (0 + (a + d + e) * k + a) d := by
      rw [e1]
      apply sw_window
      rw [e2, per_shift h _ hp a k, per_shift h _ hp (a + d) k]
      exact hne
    exact Nat.add_le_add ih (Nat.le_trans hw (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))

end LibAccSymSwitch

#print axioms LibAccSymSwitch.sw_add
#print axioms LibAccSymSwitch.tri
#print axioms LibAccSymSwitch.sw_window
#print axioms LibAccSymSwitch.per_shift
#print axioms LibAccSymSwitch.sw_periodic
