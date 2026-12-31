/-
  lib/acc/AccSubstM.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C2)): substituting input-bit
  polynomials for the gate variables of a gate-variable polynomial.
    prodQ n Q ms     product of the polynomials Q i over a mask (mulM)
    substM n Q r     r with Q i put for gate variable i
    evalM_substM     at an input x: evalM n x (substM n Q r) = evalI r (fun i => evalM n x (Q i))
    lenM_substM      lenM (substM n Q r) = Σ over monomials of r of Π lenM (Q i)  (explicit function lenS)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEvalI
import lib.acc.AccPolyAmp
import lib.acc.AccGatePoly

namespace LibAccSubstM
open LibInt LibAccMultilin LibAccPolyAmp LibAccGatePoly LibAccEvalI

/-- the constant polynomial 1 (empty mask). -/
def oneM : PolM := [(0, 1)]

theorem evalM_oneM (n x : Nat) : evalM n x oneM = 1 := by
  show 1 * ind (subB n 0 x) + 0 = 1; rw [subB_zero]; rfl

/-- product of the Q i over a mask. -/
def prodQ (n : Nat) (Q : Nat → PolM) : List Nat → PolM
  | [] => oneM
  | i :: is => mulM n (Q i) (prodQ n Q is)

theorem evalM_prodQ (n x : Nat) (Q : Nat → PolM) : ∀ ms, evalM n x (prodQ n Q ms) = monI (fun i => evalM n x (Q i)) ms
  | [] => evalM_oneM n x
  | i :: is => by
    show evalM n x (mulM n (Q i) (prodQ n Q is)) = evalM n x (Q i) * monI (fun i => evalM n x (Q i)) is
    rw [evalM_mulM, evalM_prodQ n x Q is]

/-- substitution of Q for the gate variables of r. -/
def substM (n : Nat) (Q : Nat → PolM) : List (Int × List Nat) → PolM
  | [] => []
  | (c, ms) :: r => scM c (prodQ n Q ms) ++ substM n Q r

/-- **Evaluation of a substitution.** -/
theorem evalM_substM (n x : Nat) (Q : Nat → PolM) : ∀ r, evalM n x (substM n Q r) = evalI r (fun i => evalM n x (Q i))
  | [] => rfl
  | (c, ms) :: r => by
    show evalM n x (scM c (prodQ n Q ms) ++ substM n Q r) =
      c * monI (fun i => evalM n x (Q i)) ms + evalI r (fun i => evalM n x (Q i))
    rw [evalM_app, evalM_scM, evalM_prodQ, evalM_substM n x Q r]

/-- Π over a mask of the sizes L i. -/
def lenP (L : Nat → Nat) : List Nat → Nat
  | [] => 1
  | i :: is => L i * lenP L is

/-- Σ over the monomials of r of lenP. -/
def lenS (L : Nat → Nat) : List (Int × List Nat) → Nat
  | [] => 0
  | (_, ms) :: r => lenP L ms + lenS L r

theorem lenM_prodQ (n : Nat) (Q : Nat → PolM) : ∀ ms, lenM (prodQ n Q ms) = lenP (fun i => lenM (Q i)) ms
  | [] => rfl
  | i :: is => by
    show lenM (mulM n (Q i) (prodQ n Q is)) = lenM (Q i) * lenP (fun i => lenM (Q i)) is
    rw [lenM_mulM, lenM_prodQ n Q is]

/-- **Size of a substitution.** -/
theorem lenM_substM (n : Nat) (Q : Nat → PolM) : ∀ r, lenM (substM n Q r) = lenS (fun i => lenM (Q i)) r
  | [] => rfl
  | (c, ms) :: r => by
    show lenM (scM c (prodQ n Q ms) ++ substM n Q r) = lenP (fun i => lenM (Q i)) ms + lenS (fun i => lenM (Q i)) r
    rw [lenM_app, lenM_scM, lenM_prodQ, lenM_substM n Q r]

end LibAccSubstM

#print axioms LibAccSubstM.evalM_prodQ
#print axioms LibAccSubstM.evalM_substM
#print axioms LibAccSubstM.lenM_prodQ
#print axioms LibAccSubstM.lenM_substM

#print axioms LibAccSubstM.evalM_oneM
