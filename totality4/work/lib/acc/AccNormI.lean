/-
  lib/acc/AccNormI.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1): bounds on the coefficient norm
  of gate-variable polynomials, used to choose the amplification depth j in the folding step (2 norm r < m^(2^j)).
    norm_app      norm (r ++ s) = norm r + norm s
    norm_scI      norm (scI a r) = |a| · norm r
    norm_mulI     norm (mulI r s) = norm r · norm s
    norm_powI     norm (powI r d) = (norm r)^d
    norm_constI, norm_varI
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateI

namespace LibAccNormI
open LibInt LibAccEvalI LibAccGateI

theorem norm_app : ∀ r s : List (Int × List Nat), norm (r ++ s) = norm r + norm s
  | [], s => (Nat.zero_add _).symm
  | (c, _) :: r, s => by
    show c.natAbs + norm (r ++ s) = c.natAbs + norm r + norm s
    rw [norm_app r s]; generalize c.natAbs = A; generalize norm r = B; generalize norm s = D; lib_nat

/-- |a b| = |a| |b| on core Int, by cases. -/
theorem natAbs_mul' : ∀ a b : Int, (a * b).natAbs = a.natAbs * b.natAbs
  | Int.ofNat _, Int.ofNat _ => rfl
  | Int.ofNat m, Int.negSucc n => by
    show (Int.negOfNat (m * (n + 1))).natAbs = m * (n + 1)
    generalize m * (n + 1) = q
    cases q <;> rfl
  | Int.negSucc m, Int.ofNat n => by
    show (Int.negOfNat ((m + 1) * n)).natAbs = (m + 1) * n
    generalize (m + 1) * n = q
    cases q <;> rfl
  | Int.negSucc _, Int.negSucc _ => rfl

theorem norm_scI (a : Int) : ∀ r, norm (scI a r) = a.natAbs * norm r
  | [] => (Nat.mul_zero _).symm
  | (c, _) :: r => by
    show (a * c).natAbs + norm (scI a r) = a.natAbs * (c.natAbs + norm r)
    rw [natAbs_mul', norm_scI a r]; generalize a.natAbs = A; generalize c.natAbs = B; generalize norm r = D; lib_nat

theorem norm_mulC (c : Int) (ms : List Nat) : ∀ s, norm (mulC c ms s) = c.natAbs * norm s
  | [] => (Nat.mul_zero _).symm
  | (d, _) :: s => by
    show (c * d).natAbs + norm (mulC c ms s) = c.natAbs * (d.natAbs + norm s)
    rw [natAbs_mul', norm_mulC c ms s]; generalize c.natAbs = A; generalize d.natAbs = B; generalize norm s = D; lib_nat

/-- **Norm of a product** (here an equality: the terms are not merged). -/
theorem norm_mulI : ∀ r s, norm (mulI r s) = norm r * norm s
  | [], s => (Nat.zero_mul _).symm
  | (c, ms) :: r, s => by
    show norm (mulC c ms s ++ mulI r s) = (c.natAbs + norm r) * norm s
    rw [norm_app, norm_mulC, norm_mulI r s]; generalize c.natAbs = A; generalize norm r = B; generalize norm s = D; lib_nat

theorem norm_constI (c : Int) : norm (constI c) = c.natAbs := Nat.add_zero _

theorem norm_varI (y : Nat) : norm (varI y) = 1 := rfl

/-- **Norm of a power.** -/
theorem norm_powI (r : List (Int × List Nat)) : ∀ d, norm (powI r d) = norm r ^ d
  | 0 => rfl
  | d + 1 => by
    show norm (mulI (powI r d) r) = norm r ^ d * norm r
    rw [norm_mulI, norm_powI r d]

end LibAccNormI

#print axioms LibAccNormI.norm_app
#print axioms LibAccNormI.natAbs_mul'
#print axioms LibAccNormI.norm_scI
#print axioms LibAccNormI.norm_mulI
#print axioms LibAccNormI.norm_powI

#print axioms LibAccNormI.norm_mulC
#print axioms LibAccNormI.norm_constI
#print axioms LibAccNormI.norm_varI
