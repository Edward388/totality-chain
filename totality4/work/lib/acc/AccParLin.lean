/-
  lib/acc/AccParLin.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 123: parity of n variables
  has an OF formula with one MOD_2 gate and exactly n leaves (par_formula, lv_par_formula). For De Morgan formulas
  the Khrapchenko rectangle measure gives n^2 for parity, so that measure (and every KW-game measure that charges
  parity quadratically) is not a lower bound for ACC formulas: the MOD gate solves the parity KW game at one gate.
    par, vl, cnt_vl, par_formula, lv_par_formula
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKwWalk

namespace LibAccParLin
open LibAccMagLocal LibAccMagDnf2 Found.Pnp815

def par (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (x n) (par x n)

def vl : Nat → OFL
  | 0 => .nil
  | n + 1 => .cons (.var n) (vl n)

def bit : Bool → Nat
  | true => 1
  | false => 0

theorem cnt_vl (O : List Bool → Bool) (x : Nat → Bool) : ∀ n, cntO O x 2 (vl n) = bit (par x n)
  | 0 => rfl
  | n + 1 => by
    show (match x n with | true => wrapM 2 (cntO O x 2 (vl n) + 1) | false => cntO O x 2 (vl n)) =
      bit (xor (x n) (par x n))
    rw [cnt_vl O x n]
    match x n, par x n with
    | true, true => rfl
    | true, false => rfl
    | false, true => rfl
    | false, false => rfl

theorem par_formula (O : List Bool → Bool) (x : Nat → Bool) (n : Nat) : evO O x (.modG 2 (vl n)) = par x n := by
  show (match cntO O x 2 (vl n) with | 0 => false | _ + 1 => true) = par x n
  rw [cnt_vl O x n]
  match par x n with
  | true => rfl
  | false => rfl

theorem lv_par_formula : ∀ n, lvO (.modG 2 (vl n)) = n
  | 0 => rfl
  | n + 1 => by
    show 1 + lvOL (vl n) = n + 1
    have e : lvOL (vl n) = n := lv_par_formula n
    rw [e, Nat.add_comm]

end LibAccParLin

#print axioms LibAccParLin.cnt_vl
#print axioms LibAccParLin.par_formula
#print axioms LibAccParLin.lv_par_formula
