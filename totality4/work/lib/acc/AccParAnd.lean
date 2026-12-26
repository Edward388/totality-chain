/-
  lib/acc/AccParAnd.lean — T46 shared library, P vs NP cell 5' (round 531). The AND of the parities of two disjoint
  input sets has a depth-2 MOD_6 circuit with three gates: weight 3 on S1, on S2 and on S1 u S2 (values 3*parity),
  outputs 2, 2 and 4 when the parity is odd, top accepting 4 (par_and). Key identity:
  2a + 2b + 4(a xor b) = 4(a and b) mod 6 (gadget). The top's mod-3 part carries one AND of two parities.
    gadget, sw3, md6_3z, cnt_or, pb, ind_pb, par_add, h3, aA, hA, par_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairPrefix
namespace LibAccParAnd
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccPairModM (C2m)
open LibAccPairPrefix (md6_3)

theorem gadget (a b : Bool) : md 6 (2 * ind a + 2 * ind b + 4 * ind (xor a b)) = 4 * ind (a && b) := by
  cases a <;> cases b <;> decide

theorem sw3 (P : Nat → Bool) (x : Nat → Bool) : ∀ n,
    sw (fun j => 3 * ind (P j)) x n = 3 * gsum (fun j => ind (P j && x j)) n
  | 0 => rfl
  | n + 1 => by
    show sw (fun j => 3 * ind (P j)) x n + cond (x n) (3 * ind (P n)) 0 = 3 * (gsum (fun j => ind (P j && x j)) n + ind (P n && x n))
    rw [sw3 P x n, Nat.mul_add]
    cases x n <;> cases P n <;> rfl

theorem md6_3z (C : Nat) : md 6 (3 * C) = 3 * md 2 C := md6_3 C false

theorem cnt_or (P Q : Nat → Bool) (x : Nat → Bool) (hd : ∀ j, (P j && Q j) = false) : ∀ n,
    gsum (fun j => ind ((P j || Q j) && x j)) n = gsum (fun j => ind (P j && x j)) n + gsum (fun j => ind (Q j && x j)) n := by
  intro n
  rw [← gsum_add]
  apply gsum_congr
  intro j _
  have h := hd j
  revert h
  cases P j <;> cases Q j <;> cases x j <;> intro h <;> first | rfl | exact Bool.noConfusion h

def pb (C : Nat) : Bool := Nat.beq (md 2 C) 1

theorem ind_pb (C : Nat) : ind (pb C) = md 2 C := by
  have h := md_lt (by decide : 0 < 2) C
  unfold pb
  generalize md 2 C = r at h ⊢
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | r + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 r))

theorem par_add (C D : Nat) : pb (C + D) = xor (pb C) (pb D) := by
  have e : md 2 (C + D) = md 2 (ind (pb C) + ind (pb D)) := by
    rw [ind_pb, ind_pb, md_add (by decide : 0 < 2)]
  show Nat.beq (md 2 (C + D)) 1 = xor (pb C) (pb D)
  rw [e]
  generalize pb C = a
  generalize pb D = b
  cases a <;> cases b <;> rfl

theorem h3 (C : Nat) (c : Nat) : cond (Nat.beq (md 6 (3 * C)) 3) c 0 = c * ind (pb C) := by
  rw [md6_3z]
  have h := md_lt (by decide : 0 < 2) C
  unfold pb
  generalize md 2 C = r at h ⊢
  match r, h with
  | 0, _ => exact (Nat.mul_zero c).symm
  | 1, _ => exact (Nat.mul_one c).symm
  | r + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 r))

def aA (P Q : Nat → Bool) (g j : Nat) : Nat :=
  3 * ind (cond (Nat.beq g 0) (P j) (cond (Nat.beq g 1) (Q j) (P j || Q j)))
def hA (g v : Nat) : Nat := cond (Nat.beq v 3) (cond (Nat.beq g 2) 4 2) 0

/-- **AND of two parities in depth-2 MOD_6 with three gates.** -/
theorem par_and (n : Nat) (P Q : Nat → Bool) (hd : ∀ j, (P j && Q j) = false) (x : Nat → Bool) :
    C2m 6 n 3 (aA P Q) hA (fun v => Nat.beq v 4) x
      = (pb (gsum (fun j => ind (P j && x j)) n) && pb (gsum (fun j => ind (Q j && x j)) n)) := by
  let C1 := gsum (fun j => ind (P j && x j)) n
  let C2 := gsum (fun j => ind (Q j && x j)) n
  have g0 : sw (aA P Q 0) x n = 3 * C1 := sw3 P x n
  have g1 : sw (aA P Q 1) x n = 3 * C2 := sw3 Q x n
  have g2 : sw (aA P Q 2) x n = 3 * (C1 + C2) := by
    show sw (fun j => 3 * ind (P j || Q j)) x n = _
    rw [sw3, cnt_or P Q x hd]
  show Nat.beq (md 6 (0 + hA 0 (md 6 (sw (aA P Q 0) x n)) + hA 1 (md 6 (sw (aA P Q 1) x n))
    + hA 2 (md 6 (sw (aA P Q 2) x n)))) 4 = _
  rw [g0, g1, g2]
  have e0 : hA 0 (md 6 (3 * C1)) = 2 * ind (pb C1) := h3 C1 2
  have e1 : hA 1 (md 6 (3 * C2)) = 2 * ind (pb C2) := h3 C2 2
  have e2 : hA 2 (md 6 (3 * (C1 + C2))) = 4 * ind (xor (pb C1) (pb C2)) := by
    rw [← par_add]; exact h3 (C1 + C2) 4
  rw [e0, e1, e2, Nat.zero_add, gadget]
  cases pb C1 <;> cases pb C2 <;> rfl

end LibAccParAnd

#print axioms LibAccParAnd.gadget
#print axioms LibAccParAnd.sw3
#print axioms LibAccParAnd.md6_3z
#print axioms LibAccParAnd.cnt_or
#print axioms LibAccParAnd.ind_pb
#print axioms LibAccParAnd.par_add
#print axioms LibAccParAnd.h3
#print axioms LibAccParAnd.par_and
