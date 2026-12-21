/-
  lib/acc/AccTopMaj.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C5)): the top majority of
  Beigel–Tarui Lemma 2.5. S copies (one per fixed seed) give outputs o_1 … o_S; the top function reads the integer sum
  N = Σ o_s and answers [2N > S]. When more than half of the copies are right, the majority is the right value.
    sumI l           Σ of the 0/1 outputs as an integer (= Int.ofNat (cntB l))
    majZ S N         top threshold function on the integer sum
    maj_correct      len l < 2 · #{s : o_s = f}  ⇒  majZ (len l) (sumI l) = f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateI

namespace LibAccTopMaj
open LibInt LibAccMultilin LibAccEsymB LibAccBMod LibAccGateI

def lenB : List Bool → Nat
  | [] => 0
  | _ :: l => lenB l + 1

/-- number of false entries. -/
def cntF : List Bool → Nat
  | [] => 0
  | b :: l => bv (!b) + cntF l

/-- number of entries equal to f. -/
def agree (f : Bool) (l : List Bool) : Nat :=
  match f with
  | true => cntB l
  | false => cntF l

theorem cnt_split : ∀ l : List Bool, cntB l + cntF l = lenB l
  | [] => rfl
  | b :: l => by
    show bv b + cntB l + (bv (!b) + cntF l) = lenB l + 1
    rw [← cnt_split l]
    cases b
    · show 0 + cntB l + (1 + cntF l) = cntB l + cntF l + 1; lib_nat
    · show 1 + cntB l + (0 + cntF l) = cntB l + cntF l + 1; lib_nat

/-- sum of the outputs as an integer. -/
def sumI : List Bool → Int
  | [] => 0
  | b :: l => bInt b + sumI l

theorem sumI_cnt : ∀ l, sumI l = Int.ofNat (cntB l)
  | [] => rfl
  | b :: l => by
    show bInt b + sumI l = Int.ofNat (bv b + cntB l)
    rw [sumI_cnt l]; cases b <;> rfl

/-- top threshold on the integer sum: [2N > S]. -/
def majZ (S : Nat) : Int → Bool
  | Int.ofNat n => !Nat.ble (2 * n) S
  | Int.negSucc _ => false

/-- **Majority is right when more than half of the copies are right.** -/
theorem maj_correct (f : Bool) (l : List Bool) (h : lenB l < 2 * agree f l) : majZ (lenB l) (sumI l) = f := by
  rw [sumI_cnt]
  show (!Nat.ble (2 * cntB l) (lenB l)) = f
  cases f
  · have hF : lenB l < 2 * cntF l := h
    match Nat.le.dest hF with
    | ⟨j, hj⟩ =>
      have hs := cnt_split l
      have e : 2 * cntB l + 1 + j + lenB l = lenB l + lenB l := by
        have e1 : 2 * cntB l + 1 + j + lenB l = 2 * cntB l + (lenB l + 1 + j) := by lib_nat
        rw [e1, hj]
        have e2 : 2 * cntB l + 2 * cntF l = 2 * (cntB l + cntF l) := by lib_nat
        rw [e2, hs]; lib_nat
      have e3 := add_cancel_r e
      rw [ble_of_le (Nat.le_of_lt (Nat.le.intro e3))]; rfl
  · have ht : lenB l < 2 * cntB l := h
    rw [ble_false_of_lt ht]; rfl

end LibAccTopMaj

#print axioms LibAccTopMaj.cnt_split
#print axioms LibAccTopMaj.sumI_cnt
#print axioms LibAccTopMaj.maj_correct
