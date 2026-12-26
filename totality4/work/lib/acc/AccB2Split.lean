/-
  lib/acc/AccB2Split.lean — T46 shared library, P vs NP cell 5' (round 718). **Splitting bit 1 of a count over a core.**
  For a core count k and bits R = r_1 .. r_m with count c:
  bit1 (k + c) = (xor over j of bit1 (k + r_j)) xor bit1 c xor ([m even] and bit1 k) (b2_split).
  With |K| = 4 each K + {j} has at most 5 elements, so bit1 (k + r_j) is one MOD_6 gate; this is the identity behind
  the 18-wire circuit of AccB2Top2Up7 and the recursive ~5 n^2 / 8 construction (5' round 717).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Cnf
namespace LibAccB2Split
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccB2Cnf (par par_succ bit1_succ)

def cntL : List Bool → Nat
  | [] => 0
  | b :: R => cond b 1 0 + cntL R

def lenL : List Bool → Nat
  | [] => 0
  | _ :: R => lenL R + 1

/-- xor over j of bit1 (k + r_j). -/
def F (k : Nat) : List Bool → Bool
  | [] => false
  | b :: R => xor (bit1 (k + cond b 1 0)) (F k R)

theorem par_add (k : Nat) : ∀ c, par (k + c) = xor (par k) (par c)
  | 0 => (Bool.xor_false _).symm
  | c + 1 => by
    show par (k + c + 1) = xor (par k) (par (c + 1))
    rw [par_succ, par_succ, par_add k c]
    generalize par k = a; generalize par c = b
    cases a <;> cases b <;> rfl

/-- **Splitting bit 1 of a count over a core.** -/
theorem b2_split (k : Nat) : ∀ R : List Bool,
    bit1 (k + cntL R) = xor (xor (F k R) (bit1 (cntL R))) (!(par (lenL R)) && bit1 k)
  | [] => by
    show bit1 (k + 0) = xor (xor false (bit1 0)) (!(par 0) && bit1 k)
    show bit1 k = xor (xor false false) (true && bit1 k)
    cases bit1 k <;> rfl
  | b :: R => by
    have ih := b2_split k R
    show bit1 (k + (cond b 1 0 + cntL R))
      = xor (xor (xor (bit1 (k + cond b 1 0)) (F k R)) (bit1 (cond b 1 0 + cntL R))) (!(par (lenL R + 1)) && bit1 k)
    rw [par_succ]
    cases b with
    | false =>
      show bit1 (k + (0 + cntL R)) = xor (xor (xor (bit1 (k + 0)) (F k R)) (bit1 (0 + cntL R))) (!(!par (lenL R)) && bit1 k)
      rw [Nat.zero_add, Nat.add_zero]
      rw [ih]
      generalize F k R = f; generalize bit1 (cntL R) = c; generalize par (lenL R) = p; generalize bit1 k = q
      cases f <;> cases c <;> cases p <;> cases q <;> rfl
    | true =>
      show bit1 (k + (1 + cntL R)) = xor (xor (xor (bit1 (k + 1)) (F k R)) (bit1 (1 + cntL R))) (!(!par (lenL R)) && bit1 k)
      rw [show k + (1 + cntL R) = k + cntL R + 1 by rw [Nat.add_comm 1, Nat.add_assoc], Nat.add_comm 1 (cntL R),
        bit1_succ, bit1_succ, bit1_succ, par_add, ih]
      generalize F k R = f; generalize bit1 (cntL R) = c; generalize par (lenL R) = p; generalize bit1 k = q
      generalize par k = pk; generalize par (cntL R) = pc
      cases f <;> cases c <;> cases p <;> cases q <;> cases pk <;> cases pc <;> rfl

end LibAccB2Split

#print axioms LibAccB2Split.cntL
#print axioms LibAccB2Split.lenL
#print axioms LibAccB2Split.F
#print axioms LibAccB2Split.par_add
#print axioms LibAccB2Split.b2_split
