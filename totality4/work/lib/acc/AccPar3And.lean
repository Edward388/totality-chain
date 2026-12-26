/-
  lib/acc/AccPar3And.lean — T46 shared library, P vs NP cell 5' (round 942). **Any AND of three block parities has a
  depth-2 MOD_6 circuit with seven gates** (so targets built from a constant number of block parities give no
  lower bound against a MOD_6 top; PNP_MAG 933). Gates: weight 3 on each nonempty union of the disjoint blocks
  P, Q, R (values 3 * parity), outputs 4 on singletons and the triple, 2 on pairs, top accepting 4 (par3_and).
  Key identity: 4a + 4b + 4c + 2(a xor b) + 2(a xor c) + 2(b xor c) + 4(a xor b xor c) = 4abc mod 6 (gadget3),
  i.e. abc = a + b + c - (a xor b) - (a xor c) - (b xor c) + (a xor b xor c) mod 3. Lean 4 core only, proofs by
  hand, no axioms.
-/
import lib.acc.AccParAnd
namespace LibAccPar3And
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccPairModM (C2m)
open LibAccParAnd (sw3 cnt_or pb par_add h3)

theorem gadget3 (a b c : Bool) :
    md 6 (4 * ind a + 4 * ind b + 4 * ind c + 2 * ind (xor a b) + 2 * ind (xor a c) + 2 * ind (xor b c)
      + 4 * ind (xor (xor a b) c)) = 4 * ind (a && b && c) := by
  cases a <;> cases b <;> cases c <;> decide

def mask (P Q R : Nat → Bool) (g j : Nat) : Bool :=
  cond (Nat.beq g 0) (P j) (cond (Nat.beq g 1) (Q j) (cond (Nat.beq g 2) (R j) (cond (Nat.beq g 3) (P j || Q j)
    (cond (Nat.beq g 4) (P j || R j) (cond (Nat.beq g 5) (Q j || R j) (P j || Q j || R j))))))

def aB (P Q R : Nat → Bool) (g j : Nat) : Nat := 3 * ind (mask P Q R g j)

def hB (g v : Nat) : Nat :=
  cond (Nat.beq v 3) (cond (Nat.beq g 3 || Nat.beq g 4 || Nat.beq g 5) 2 4) 0

theorem dis_or (P Q R : Nat → Bool) (hPR : ∀ j, (P j && R j) = false) (hQR : ∀ j, (Q j && R j) = false) :
    ∀ j, ((P j || Q j) && R j) = false := fun j => by
  have h1 := hPR j
  have h2 := hQR j
  revert h1 h2
  cases P j <;> cases Q j <;> cases R j <;> intro h1 h2 <;> first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

/-- **AND of three parities in depth-2 MOD_6 with seven gates.** -/
theorem par3_and (n : Nat) (P Q R : Nat → Bool) (hPQ : ∀ j, (P j && Q j) = false) (hPR : ∀ j, (P j && R j) = false)
    (hQR : ∀ j, (Q j && R j) = false) (x : Nat → Bool) :
    C2m 6 n 7 (aB P Q R) hB (fun v => Nat.beq v 4) x
      = (pb (gsum (fun j => ind (P j && x j)) n) && pb (gsum (fun j => ind (Q j && x j)) n)
          && pb (gsum (fun j => ind (R j && x j)) n)) := by
  let C1 := gsum (fun j => ind (P j && x j)) n
  let C2 := gsum (fun j => ind (Q j && x j)) n
  let C3 := gsum (fun j => ind (R j && x j)) n
  have g0 : sw (aB P Q R 0) x n = 3 * C1 := sw3 P x n
  have g1 : sw (aB P Q R 1) x n = 3 * C2 := sw3 Q x n
  have g2 : sw (aB P Q R 2) x n = 3 * C3 := sw3 R x n
  have g3 : sw (aB P Q R 3) x n = 3 * (C1 + C2) := by
    show sw (fun j => 3 * ind (P j || Q j)) x n = _
    rw [sw3, cnt_or P Q x hPQ]
  have g4 : sw (aB P Q R 4) x n = 3 * (C1 + C3) := by
    show sw (fun j => 3 * ind (P j || R j)) x n = _
    rw [sw3, cnt_or P R x hPR]
  have g5 : sw (aB P Q R 5) x n = 3 * (C2 + C3) := by
    show sw (fun j => 3 * ind (Q j || R j)) x n = _
    rw [sw3, cnt_or Q R x hQR]
  have g6 : sw (aB P Q R 6) x n = 3 * (C1 + C2 + C3) := by
    show sw (fun j => 3 * ind (P j || Q j || R j)) x n = _
    rw [sw3, cnt_or (fun j => P j || Q j) R x (dis_or P Q R hPR hQR), cnt_or P Q x hPQ]
  show Nat.beq (md 6 (0 + hB 0 (md 6 (sw (aB P Q R 0) x n)) + hB 1 (md 6 (sw (aB P Q R 1) x n))
    + hB 2 (md 6 (sw (aB P Q R 2) x n)) + hB 3 (md 6 (sw (aB P Q R 3) x n)) + hB 4 (md 6 (sw (aB P Q R 4) x n))
    + hB 5 (md 6 (sw (aB P Q R 5) x n)) + hB 6 (md 6 (sw (aB P Q R 6) x n)))) 4 = _
  rw [g0, g1, g2, g3, g4, g5, g6]
  have e0 : hB 0 (md 6 (3 * C1)) = 4 * ind (pb C1) := h3 C1 4
  have e1 : hB 1 (md 6 (3 * C2)) = 4 * ind (pb C2) := h3 C2 4
  have e2 : hB 2 (md 6 (3 * C3)) = 4 * ind (pb C3) := h3 C3 4
  have e3 : hB 3 (md 6 (3 * (C1 + C2))) = 2 * ind (xor (pb C1) (pb C2)) := by
    rw [← par_add]; exact h3 (C1 + C2) 2
  have e4 : hB 4 (md 6 (3 * (C1 + C3))) = 2 * ind (xor (pb C1) (pb C3)) := by
    rw [← par_add]; exact h3 (C1 + C3) 2
  have e5 : hB 5 (md 6 (3 * (C2 + C3))) = 2 * ind (xor (pb C2) (pb C3)) := by
    rw [← par_add]; exact h3 (C2 + C3) 2
  have e6 : hB 6 (md 6 (3 * (C1 + C2 + C3))) = 4 * ind (xor (xor (pb C1) (pb C2)) (pb C3)) := by
    rw [← par_add, ← par_add]; exact h3 (C1 + C2 + C3) 4
  rw [e0, e1, e2, e3, e4, e5, e6, Nat.zero_add]
  have q : ∀ s, 4 * ind (pb C1) + 4 * ind (pb C2) + 4 * ind (pb C3) + 2 * ind (xor (pb C1) (pb C2))
      + 2 * ind (xor (pb C1) (pb C3)) + 2 * ind (xor (pb C2) (pb C3)) + 4 * ind (xor (xor (pb C1) (pb C2)) (pb C3)) = s →
      Nat.beq (md 6 s) 4 = (pb C1 && pb C2 && pb C3) := by
    intro s hs
    rw [← hs, gadget3]
    cases pb C1 <;> cases pb C2 <;> cases pb C3 <;> rfl
  exact q _ rfl

end LibAccPar3And

#print axioms LibAccPar3And.gadget3
#print axioms LibAccPar3And.dis_or
#print axioms LibAccPar3And.par3_and
