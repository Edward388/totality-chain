/-
  lib/acc/AccSatCostB6.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  sixth piece of the counted build (AccSatCostB): the AND list of the SYM gate, symL P K = posL P ++ K copies of negL P
  (AccPolAnd, AccSymSeed), in the counted model (one count per written cell: repL writes, appL copies its left list).
    posC, negC, pos_spec, neg_spec      posL, negL with count 2·|posL P|, 2·|negL P|
    repKC, repK_spec                    repK l K with count K·|l|
    symC, sym_spec                      symL P K with count 3·|posL P| + (K + 2)·|negL P|
    sym_le                              count ≤ 3·|symL P K| + 2·|negL P|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB5

namespace LibAccSatCostB6
open LibInt LibAccEvalI LibAccPolAnd LibAccSymSeed

def posC : List (Int × List Nat) → List (List Nat) × Nat
  | [] => ([], 0)
  | (c, ms) :: r => (appL (repL ms c.toNat) (posC r).1, (posC r).2 + 2 * c.toNat)

def negC : List (Int × List Nat) → List (List Nat) × Nat
  | [] => ([], 0)
  | (c, ms) :: r => (appL (repL ms (-c).toNat) (negC r).1, (negC r).2 + 2 * (-c).toNat)

theorem ar2 (a b x : Nat) (h : a = 2 * b) : a + 2 * x = 2 * (x + b) := by rw [h]; lib_nat

theorem pos_spec : ∀ P, posC P = (posL P, 2 * lenL (posL P))
  | [] => rfl
  | (c, ms) :: r => by
    show (appL (repL ms c.toNat) (posC r).1, (posC r).2 + 2 * c.toNat) = (appL (repL ms c.toNat) (posL r), _)
    rw [pos_spec r]
    show (_, 2 * lenL (posL r) + 2 * c.toNat) = (_, 2 * lenL (appL (repL ms c.toNat) (posL r)))
    rw [lenL_app, lenL_rep, ar2 _ _ _ rfl]

theorem neg_spec : ∀ P, negC P = (negL P, 2 * lenL (negL P))
  | [] => rfl
  | (c, ms) :: r => by
    show (appL (repL ms (-c).toNat) (negC r).1, (negC r).2 + 2 * (-c).toNat) = (appL (repL ms (-c).toNat) (negL r), _)
    rw [neg_spec r]
    show (_, 2 * lenL (negL r) + 2 * (-c).toNat) = (_, 2 * lenL (appL (repL ms (-c).toNat) (negL r)))
    rw [lenL_app, lenL_rep, ar2 _ _ _ rfl]

def repKC (l : List (List Nat)) : Nat → List (List Nat) × Nat
  | 0 => ([], 0)
  | K + 1 => (appL l (repKC l K).1, (repKC l K).2 + lenL l)

theorem repK_spec (l : List (List Nat)) : ∀ K, repKC l K = (repK l K, K * lenL l)
  | 0 => by show (([] : List (List Nat)), 0) = ([], 0 * lenL l); rw [Nat.zero_mul]
  | K + 1 => by
    show (appL l (repKC l K).1, (repKC l K).2 + lenL l) = (appL l (repK l K), (K + 1) * lenL l)
    rw [repK_spec l K]
    show (_, K * lenL l + lenL l) = (_, (K + 1) * lenL l)
    rw [show K * lenL l + lenL l = (K + 1) * lenL l by generalize lenL l = a; lib_nat]

/-- symL with its count. -/
def symC (P : List (Int × List Nat)) (K : Nat) : List (List Nat) × Nat :=
  (appL (posC P).1 (repKC (negC P).1 K).1,
   (posC P).2 + (negC P).2 + (repKC (negC P).1 K).2 + lenL (posC P).1)

theorem sym_spec (P : List (Int × List Nat)) (K : Nat) :
    symC P K = (symL P K, 3 * lenL (posL P) + (K + 2) * lenL (negL P)) := by
  unfold symC
  rw [pos_spec, neg_spec, repK_spec]
  show (appL (posL P) (repK (negL P) K), _) = (appL (posL P) (repK (negL P) K), _)
  rw [show 2 * lenL (posL P) + 2 * lenL (negL P) + K * lenL (negL P) + lenL (posL P) =
    3 * lenL (posL P) + (K + 2) * lenL (negL P) by generalize lenL (posL P) = a; generalize lenL (negL P) = b; lib_nat]

/-- **Counted SYM AND list**: linear in its length. -/
theorem sym_le (P : List (Int × List Nat)) (K : Nat) :
    (symC P K).2 ≤ 3 * lenL (symL P K) + 2 * lenL (negL P) := by
  rw [sym_spec]
  show 3 * lenL (posL P) + (K + 2) * lenL (negL P) ≤ 3 * lenL (appL (posL P) (repK (negL P) K)) + 2 * lenL (negL P)
  rw [lenL_app, lenL_repK]
  generalize lenL (posL P) = a
  generalize lenL (negL P) = b
  refine Nat.le_trans (Nat.le_of_eq (show 3 * a + (K + 2) * b = 3 * a + K * b + 2 * b by lib_nat)) ?_
  have e : 3 * (a + K * b) + 2 * b = 3 * a + 3 * (K * b) + 2 * b := by lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3))) _) _

end LibAccSatCostB6

#print axioms LibAccSatCostB6.ar2
#print axioms LibAccSatCostB6.pos_spec
#print axioms LibAccSatCostB6.neg_spec
#print axioms LibAccSatCostB6.repK_spec
#print axioms LibAccSatCostB6.sym_spec
#print axioms LibAccSatCostB6.sym_le
