/-
  lib/acc/AccSatCostB7.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  seventh piece of the counted build (AccSatCostB): the polynomial operations of the layer fold (AccGateI: scI, mulC,
  mulI) in the counted model (one count per written term and per copied monomial index).
    nT                      the number of terms
    WdLe W r                every monomial of r has at most W indices
    scC, sc_spec            scI a r with count nT r
    mulCC, mulC_spec        mulC c ms s with count nT s · (|ms| + 1)
    mulIC, mulI_val, mulI_le
                            mulI r s with count ≤ nT r · nT s · (W + 2) when WdLe W r (the term products and the
                            copy of each block)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB6

namespace LibAccSatCostB7
open LibAccGateI

/-- the number of terms. -/
def nT : List (Int × List Nat) → Nat
  | [] => 0
  | _ :: r => nT r + 1

/-- every monomial has at most W indices. -/
def WdLe (W : Nat) : List (Int × List Nat) → Prop
  | [] => True
  | (_, ms) :: r => ms.length ≤ W ∧ WdLe W r

def scC (a : Int) (r : List (Int × List Nat)) : List (Int × List Nat) × Nat := (scI a r, nT r)
theorem sc_spec (a : Int) (r : List (Int × List Nat)) : scC a r = (scI a r, nT r) := rfl

def mulCC (c : Int) (ms : List Nat) : List (Int × List Nat) → List (Int × List Nat) × Nat
  | [] => ([], 0)
  | (d, ns) :: s => ((c * d, ms ++ ns) :: (mulCC c ms s).1, (mulCC c ms s).2 + (ms.length + 1))

theorem mulC_spec (c : Int) (ms : List Nat) : ∀ s, mulCC c ms s = (mulC c ms s, nT s * (ms.length + 1))
  | [] => by show (([] : List (Int × List Nat)), 0) = ([], 0 * (ms.length + 1)); rw [Nat.zero_mul]
  | (d, ns) :: s => by
    show ((c * d, ms ++ ns) :: (mulCC c ms s).1, (mulCC c ms s).2 + (ms.length + 1)) =
      ((c * d, ms ++ ns) :: mulC c ms s, (nT s + 1) * (ms.length + 1))
    rw [mulC_spec c ms s]
    show (_, nT s * (ms.length + 1) + (ms.length + 1)) = (_, (nT s + 1) * (ms.length + 1))
    rw [show nT s * (ms.length + 1) + (ms.length + 1) = (nT s + 1) * (ms.length + 1) by
      generalize nT s = a; generalize ms.length = b; lib_nat]

theorem nT_mulC (c : Int) (ms : List Nat) : ∀ s, nT (mulC c ms s) = nT s
  | [] => rfl
  | (_, _) :: s => congrArg (· + 1) (nT_mulC c ms s)

/-- mulI with its count (products of one block, then the copy of that block into the result). -/
def mulIC : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat) × Nat
  | [], _ => ([], 0)
  | (c, ms) :: r, s => (mulC c ms s ++ (mulIC r s).1, (mulIC r s).2 + ((mulCC c ms s).2 + nT (mulC c ms s)))

theorem mulI_val : ∀ r s, (mulIC r s).1 = mulI r s
  | [], _ => rfl
  | (c, ms) :: r, s => by
    show mulC c ms s ++ (mulIC r s).1 = mulC c ms s ++ mulI r s
    rw [mulI_val r s]

theorem ar_mul (C x s W l : Nat) (hl : l ≤ W) (hC : C ≤ x * s * (W + 2)) :
    C + (s * (l + 1) + s) ≤ (x + 1) * s * (W + 2) := by
  have h1 : s * (l + 1) + s ≤ s * (W + 2) := by
    have : s * (l + 1) + s = s * (l + 2) := by lib_nat
    rw [this]; exact Nat.mul_le_mul_left s (Nat.add_le_add_right hl 2)
  refine Nat.le_trans (Nat.add_le_add hC h1) (Nat.le_of_eq ?_)
  generalize W + 2 = V
  lib_nat

/-- **Counted product**: at most nT r · nT s · (W + 2). -/
theorem mulI_le (W : Nat) : ∀ r s, WdLe W r → (mulIC r s).2 ≤ nT r * nT s * (W + 2)
  | [], _, _ => Nat.zero_le _
  | (c, ms) :: r, s, ⟨hl, hr⟩ => by
    show (mulIC r s).2 + ((mulCC c ms s).2 + nT (mulC c ms s)) ≤ (nT r + 1) * nT s * (W + 2)
    rw [mulC_spec, nT_mulC]
    exact ar_mul _ _ _ W _ hl (mulI_le W r s hr)

end LibAccSatCostB7

#print axioms LibAccSatCostB7.sc_spec
#print axioms LibAccSatCostB7.mulC_spec
#print axioms LibAccSatCostB7.nT_mulC
#print axioms LibAccSatCostB7.mulI_val
#print axioms LibAccSatCostB7.ar_mul
#print axioms LibAccSatCostB7.mulI_le
