/-
  lib/DistinctB.lean — T46 shared library, cycle 145: fast distinctness of natural-number lists (sort + adjacent comparison).

    strictB l           adjacent elements strictly increasing (Nat.blt)
    strict_cnt          strictB l = true ⇒ cnt x l ≤ 1 for all x
    distinctB l         strictB (isort l)
    distinctB_sound     distinctB l = true ⇒ ∀ x, cnt x l ≤ 1     (back to the original list via isort_cnt)
  (Computational certificate for pigeonhole / lists of distinct residues; LibDist.Dist compares pairs by equality test, so O(n²).)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.InsSort

namespace LibDistB
open LibBoolNat LibISort

def strictB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => cond (Nat.blt a b) (strictB (b :: l)) false

/-- In a strictly increasing list, only values larger than the head appear in the tail. -/
theorem strict_lt : ∀ (a : Nat) (l : List Nat), strictB (a :: l) = true → ∀ y, cnt y l ≠ 0 → a < y
  | _, [], _, y, hy => absurd rfl hy
  | a, b :: l, h, y, hy => by
    have h' : cond (Nat.blt a b) (strictB (b :: l)) false = true := h
    cases hab : Nat.blt a b
    · rw [hab] at h'; exact Bool.noConfusion h'
    · rw [hab] at h'
      have hlt := blt_lt hab
      cases hyb : Nat.beq y b
      · have : cnt y l ≠ 0 := by
          intro hz; apply hy; show cond (Nat.beq y b) 1 0 + cnt y l = 0; rw [hyb, hz]; rfl
        exact Nat.lt_trans hlt (strict_lt b l h' y this)
      · rw [beq_eq hyb]; exact hlt

theorem strict_cnt : ∀ l, strictB l = true → ∀ x, cnt x l ≤ 1
  | [], _, _ => Nat.zero_le 1
  | a :: l, h, x => by
    have htail : strictB l = true := by
      cases l with
      | nil => rfl
      | cons b t =>
        have h' : cond (Nat.blt a b) (strictB (b :: t)) false = true := h
        cases hab : Nat.blt a b
        · rw [hab] at h'; exact Bool.noConfusion h'
        · rw [hab] at h'; exact h'
    show cond (Nat.beq x a) 1 0 + cnt x l ≤ 1
    cases hxa : Nat.beq x a
    · show 0 + cnt x l ≤ 1; rw [Nat.zero_add]; exact strict_cnt l htail x
    · have e := beq_eq hxa
      have hz : cnt x l = 0 := by
        cases hc : cnt x l with
        | zero => rfl
        | succ c => exact absurd (strict_lt a l h x (by rw [hc]; exact fun h0 => Nat.noConfusion h0)) (by rw [e]; exact Nat.lt_irrefl a)
      rw [hz]; exact Nat.le_refl 1

def distinctB (l : List Nat) : Bool := strictB (isort l)

theorem distinctB_sound {l : List Nat} (h : distinctB l = true) : ∀ x, cnt x l ≤ 1 := fun x => by
  rw [← isort_cnt x l]; exact strict_cnt (isort l) h x

example : distinctB [7, 3, 9, 1, 4, 8] = true := by decide
example : distinctB [7, 3, 9, 3] = false := by decide

end LibDistB

#print axioms LibDistB.strict_lt
#print axioms LibDistB.strict_cnt
#print axioms LibDistB.distinctB_sound
