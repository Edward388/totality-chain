/-
  lib/acc/AccEsymB.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): on 0/1 values the
  elementary symmetric polynomial e_k is the binomial coefficient of the count, so C(c, p^j) of a gate count c is a
  symmetric polynomial of degree p^j in the gate outputs.
    cntB l           the number of true entries of l
    eB l k           e_k of the 0/1 values of l (the usual dynamic program: e_k(b :: l) = e_k(l) + b · e_(k−1)(l))
    eB_count         eB l k = C(cntB l, k)
    eB_zero          eB l 0 = 1;  eB_big: k > cntB l → eB l k = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasC
import lib.acc.AccMultilin

namespace LibAccEsymB
open LibBinom LibAccMultilin LibAccLucasC

def cntB : List Bool → Nat
  | [] => 0
  | b :: l => bv b + cntB l

/-- e_k of the 0/1 values of l. -/
def eB : List Bool → Nat → Nat
  | [], k => match k with
    | 0 => 1
    | _ + 1 => 0
  | b :: l, k => match k with
    | 0 => 1
    | k + 1 => eB l (k + 1) + bv b * eB l k

/-- **e_k on 0/1 values is the binomial coefficient of the count.** -/
theorem eB_count : ∀ (l : List Bool) (k : Nat), eB l k = C (cntB l) k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => (C_zero_right _).symm
  | b :: l, k + 1 => by
    show eB l (k + 1) + bv b * eB l k = C (bv b + cntB l) (k + 1)
    rw [eB_count l (k + 1), eB_count l k]
    cases b with
    | true =>
      show C (cntB l) (k + 1) + 1 * C (cntB l) k = C (1 + cntB l) (k + 1)
      rw [show 1 + cntB l = cntB l + 1 by lib_nat, pascal]; lib_nat
    | false =>
      show C (cntB l) (k + 1) + 0 * C (cntB l) k = C (0 + cntB l) (k + 1)
      rw [Nat.zero_add]; lib_nat

theorem eB_zero (l : List Bool) : eB l 0 = 1 := by rw [eB_count, C_zero_right]

theorem eB_big (l : List Bool) (k : Nat) (h : cntB l < k) : eB l k = 0 := by
  rw [eB_count]; exact C_lt_zero h

end LibAccEsymB

#print axioms LibAccEsymB.cntB
#print axioms LibAccEsymB.eB
#print axioms LibAccEsymB.eB_count
#print axioms LibAccEsymB.eB_zero
#print axioms LibAccEsymB.eB_big
