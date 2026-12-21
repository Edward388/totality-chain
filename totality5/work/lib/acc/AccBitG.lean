/-
  lib/acc/AccBitG.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the bit function of the encoded
  witness as a plain Lean function (requested by window 5, 2026-12-19 22:18 PST). bitG F t z i walks the field
  elements block by block (block length 2^(t+1)): inside a block it returns dotB of the mask getW (cube (t+1)) i with
  the (t+1)-bit code of the outer value cfL z at that element; past the last block it returns false. bitG_eq:
  bitG F t z i = bitAt (encAG F t z) i for every i.
    goG, bitG, add_sub_l, goG_eq, bitG_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncGBit

namespace LibAccBitG
open DetChain LibRing LibPoly LibAccEwSplit LibAccEwParity LibAccHadAgree LibAccNWGen LibAccAdvice LibAccEncW
open LibAccFieldTable LibKumTower LibAccEncG LibAccAmpG LibAccEncGBit

section
variable {R : Type} (F : FFData R)

def goG (t : Nat) (p : List R) : List R → Nat → Bool
  | [], _ => false
  | x :: xs, i => match Nat.decLt i (2 ^ (t + 1)) with
    | isTrue _ => dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x)
    | isFalse _ => goG t p xs (i - 2 ^ (t + 1))

/-- The bit at position i of the encoded witness. -/
def bitG (t : Nat) (z : List Bool) (i : Nat) : Bool := goG F t (cfL F z) F.els i

theorem add_sub_l : ∀ (a k : Nat), a + k - a = k
  | 0, k => Nat.zero_add k
  | a + 1, k => by
    have e : a + 1 + k = Nat.succ (a + k) := by lib_nat
    rw [e, Nat.succ_sub_succ]
    exact add_sub_l a k

theorem bitAt_nil : ∀ i : Nat, bitAt [] i = false
  | _ => rfl

theorem goG_eq (t : Nat) (p : List R) : ∀ (xs : List R) (i : Nat),
    goG F t p xs i = bitAt (bindR (fun x => mpN (fun w => dotB w (symb F (t + 1) p x)) (cube (t + 1))) xs) i
  | [], i => (bitAt_nil i).symm
  | x :: xs, i => by
    have hl : (mpN (fun w => dotB w (symb F (t + 1) p x)) (cube (t + 1))).length = 2 ^ (t + 1) := by
      rw [len_mpN, LibAccEwAvg.len_cube]
    show (match Nat.decLt i (2 ^ (t + 1)) with
      | isTrue _ => dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x)
      | isFalse _ => goG F t p xs (i - 2 ^ (t + 1))) =
      bitAt (mpN (fun w => dotB w (symb F (t + 1) p x)) (cube (t + 1)) ++
        bindR (fun x => mpN (fun w => dotB w (symb F (t + 1) p x)) (cube (t + 1))) xs) i
    cases Nat.decLt i (2 ^ (t + 1)) with
    | isTrue h =>
      show dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x) = _
      rw [bitAt_app_l _ _ i (hl ▸ h), bitAt_mpN _ (cube (t + 1)) i (by rw [LibAccEwAvg.len_cube]; exact h)]
    | isFalse h =>
      show goG F t p xs (i - 2 ^ (t + 1)) = _
      match Nat.le.dest (Nat.ge_of_not_lt h) with
      | ⟨k, hk⟩ =>
        rw [← hk, add_sub_l]
        have e : 2 ^ (t + 1) + k = (mpN (fun w => dotB w (symb F (t + 1) p x)) (cube (t + 1))).length + k := by rw [hl]
        rw [e, bitAt_app_r]
        exact goG_eq t p xs k

/-- **bitG is the bit function of the encoded witness.** -/
theorem bitG_eq (t : Nat) (z : List Bool) (i : Nat) : bitG F t z i = bitAt (encAG F t z) i :=
  goG_eq F t (cfL F z) F.els i

end

end LibAccBitG

#print axioms LibAccBitG.add_sub_l
#print axioms LibAccBitG.bitAt_nil
#print axioms LibAccBitG.goG_eq
#print axioms LibAccBitG.bitG_eq
