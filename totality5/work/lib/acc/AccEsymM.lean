/-
  lib/acc/AccEsymM.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, MOD p^e gates over AND gates): the
  elementary symmetric polynomial e_k of AND gates (bit masks) as one bit-mask polynomial, whose value at every
  input is C(number of true AND gates, k) (lib/acc/AccMultilin, lib/acc/AccEsymB, lib/acc/AccGatePoly).
    esymM n ms k     e_k(ms): e_(k+1)(M :: ms) = e_(k+1)(ms) + M · e_k(ms)  (masks multiplied by OR)
    evalM_esymM      value at x = C(cntN n x ms, k)
    lenM_esymM       C(|ms|, k) monomials
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEsymB
import lib.acc.AccGatePoly

namespace LibAccEsymM
open LibInt LibBinom LibAccMultilin LibAccLucasC LibAccEsymB LibAccGatePoly

def esymM (n : Nat) : List Nat → Nat → PolM
  | [], k => match k with
    | 0 => [(0, 1)]
    | _ + 1 => []
  | M :: ms, k => match k with
    | 0 => [(0, 1)]
    | k + 1 => esymM n ms (k + 1) ++ mulM n [(M, 1)] (esymM n ms k)

def lenL : List Nat → Nat
  | [] => 0
  | _ :: l => lenL l + 1

theorem eval_one (n x : Nat) : evalM n x [(0, 1)] = 1 := by
  show 1 * ind (subB n 0 x) + 0 = 1; rw [subB_zero]; rfl

theorem eval_mono (n x M : Nat) : evalM n x [(M, 1)] = ind (subB n M x) := by
  show 1 * ind (subB n M x) + 0 = _; generalize ind (subB n M x) = a; lib_int

theorem ind_ofNat (b : Bool) : ind b = Int.ofNat (bv b) := by cases b <;> rfl

/-- **The value of e_k of AND gates is C(count, k).** -/
theorem evalM_esymM (n x : Nat) : ∀ (ms : List Nat) (k : Nat), evalM n x (esymM n ms k) = Int.ofNat (C (cntN n x ms) k)
  | [], 0 => eval_one n x
  | [], _ + 1 => rfl
  | _ :: _, 0 => by rw [C_zero_right]; exact eval_one n x
  | M :: ms, k + 1 => by
    show evalM n x (esymM n ms (k + 1) ++ mulM n [(M, 1)] (esymM n ms k)) = Int.ofNat (C (bv (subB n M x) + cntN n x ms) (k + 1))
    rw [evalM_app, evalM_mulM, eval_mono, evalM_esymM n x ms (k + 1), evalM_esymM n x ms k, ind_ofNat]
    cases subB n M x with
    | true =>
      rw [show bv true + cntN n x ms = cntN n x ms + 1 by show 1 + _ = _; lib_nat, pascal]
      show Int.ofNat (C (cntN n x ms) (k + 1)) + Int.ofNat 1 * Int.ofNat (C (cntN n x ms) k)
        = Int.ofNat (C (cntN n x ms) k) + Int.ofNat (C (cntN n x ms) (k + 1))
      generalize Int.ofNat (C (cntN n x ms) (k + 1)) = a; generalize Int.ofNat (C (cntN n x ms) k) = b; lib_int
    | false =>
      rw [show bv false + cntN n x ms = cntN n x ms by show 0 + _ = _; lib_nat]
      show Int.ofNat (C (cntN n x ms) (k + 1)) + Int.ofNat 0 * Int.ofNat (C (cntN n x ms) k) = _
      generalize Int.ofNat (C (cntN n x ms) (k + 1)) = a; generalize Int.ofNat (C (cntN n x ms) k) = b; lib_int

/-- **e_k of |ms| AND gates has C(|ms|, k) monomials.** -/
theorem lenM_esymM (n : Nat) : ∀ (ms : List Nat) (k : Nat), lenM (esymM n ms k) = C (lenL ms) k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => by rw [C_zero_right]; rfl
  | M :: ms, k + 1 => by
    show lenM (esymM n ms (k + 1) ++ mulM n [(M, 1)] (esymM n ms k)) = C (lenL ms + 1) (k + 1)
    rw [lenM_app, lenM_mulM, lenM_esymM n ms (k + 1), lenM_esymM n ms k, pascal]
    show _ = _; generalize C (lenL ms) k = a; generalize C (lenL ms) (k + 1) = b; show b + (0 + 1) * a = a + b; lib_nat

end LibAccEsymM

#print axioms LibAccEsymM.esymM
#print axioms LibAccEsymM.lenL
#print axioms LibAccEsymM.eval_one
#print axioms LibAccEsymM.eval_mono
#print axioms LibAccEsymM.ind_ofNat
#print axioms LibAccEsymM.evalM_esymM
#print axioms LibAccEsymM.lenM_esymM
