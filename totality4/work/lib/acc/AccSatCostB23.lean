/-
  lib/acc/AccSatCostB23.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count: the restriction
  step orRest and the term pruning step prune in the counted model (value, count).
    rsC, rsC_val, rsC_cnt     counted restriction rs k a: value rs k a f, count szA f + (k + 2)·lvA f
                              (one unit per gate, k + 2 per variable leaf: compare, scan of a, write)
    rsAllC, rsAll_val, rsAll_cnt   all restrictions over a list of assignments: count len · (szA f + (k + 2)·lvA f)
    orRestC, orRestC_val, orRestC_cnt  orRest k f: value orRest k f, count 2^k·(szA f + (k + 2)·lvA f) + 1
    allLtC, pruneC, pruneC_val, pruneC_cnt, cellsP_le   prune n L: value prune n L, count Σ (|ms| + 1) ≤ |L|·(W + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatSave

namespace LibAccSatCostB23
open Found.Pnp815 LibAccRestrict LibAccSatTable LibAccLayerC

mutual
def rsC (k : Nat) (a : List Bool) : AF → AF × Nat
  | .var i => match Nat.blt i k with
    | true => (cst (nthB a i), k + 2)
    | false => (.var (i - k), k + 2)
  | .neg f => (.neg (rsC k a f).1, (rsC k a f).2 + 1)
  | .andG l => (.andG (rsLC k a l).1, (rsLC k a l).2 + 1)
  | .orG l => (.orG (rsLC k a l).1, (rsLC k a l).2 + 1)
  | .modG m l => (.modG m (rsLC k a l).1, (rsLC k a l).2 + 1)
def rsLC (k : Nat) (a : List Bool) : AFL → AFL × Nat
  | .nil => (.nil, 0)
  | .cons f l => (.cons (rsC k a f).1 (rsLC k a l).1, (rsC k a f).2 + (rsLC k a l).2)
end

mutual
theorem rsC_val (k : Nat) (a : List Bool) : ∀ f : AF, (rsC k a f).1 = rs k a f
  | .var i => by
    show (match Nat.blt i k with | true => (cst (nthB a i), k + 2) | false => (AF.var (i - k), k + 2)).1 =
      (match Nat.blt i k with | true => cst (nthB a i) | false => .var (i - k))
    cases Nat.blt i k <;> rfl
  | .neg f => by show AF.neg (rsC k a f).1 = AF.neg (rs k a f); rw [rsC_val k a f]
  | .andG l => by show AF.andG (rsLC k a l).1 = AF.andG (rsL k a l); rw [rsLC_val k a l]
  | .orG l => by show AF.orG (rsLC k a l).1 = AF.orG (rsL k a l); rw [rsLC_val k a l]
  | .modG m l => by show AF.modG m (rsLC k a l).1 = AF.modG m (rsL k a l); rw [rsLC_val k a l]
theorem rsLC_val (k : Nat) (a : List Bool) : ∀ l : AFL, (rsLC k a l).1 = rsL k a l
  | .nil => rfl
  | .cons f l => by
    show AFL.cons (rsC k a f).1 (rsLC k a l).1 = AFL.cons (rs k a f) (rsL k a l)
    rw [rsC_val k a f, rsLC_val k a l]
end

mutual
theorem rsC_cnt (k : Nat) (a : List Bool) : ∀ f : AF, (rsC k a f).2 = szA f + (k + 2) * lvA f
  | .var i => by
    show (match Nat.blt i k with | true => (cst (nthB a i), k + 2) | false => (AF.var (i - k), k + 2)).2 =
      0 + (k + 2) * 1
    rw [Nat.mul_one, Nat.zero_add]
    cases Nat.blt i k <;> rfl
  | .neg f => by
    show (rsC k a f).2 + 1 = (szA f + 1) + (k + 2) * lvA f
    rw [rsC_cnt k a f]; generalize szA f = s; generalize lvA f = v; lib_nat
  | .andG l => by
    show (rsLC k a l).2 + 1 = (szL l + 1) + (k + 2) * lvL l
    rw [rsLC_cnt k a l]; generalize szL l = s; generalize lvL l = v; lib_nat
  | .orG l => by
    show (rsLC k a l).2 + 1 = (szL l + 1) + (k + 2) * lvL l
    rw [rsLC_cnt k a l]; generalize szL l = s; generalize lvL l = v; lib_nat
  | .modG m l => by
    show (rsLC k a l).2 + 1 = (szL l + 1) + (k + 2) * lvL l
    rw [rsLC_cnt k a l]; generalize szL l = s; generalize lvL l = v; lib_nat
theorem rsLC_cnt (k : Nat) (a : List Bool) : ∀ l : AFL, (rsLC k a l).2 = szL l + (k + 2) * lvL l
  | .nil => rfl
  | .cons f l => by
    show (rsC k a f).2 + (rsLC k a l).2 = (szA f + szL l) + (k + 2) * (lvA f + lvL l)
    rw [rsC_cnt k a f, rsLC_cnt k a l]
    generalize szA f = s; generalize lvA f = v; generalize szL l = s'; generalize lvL l = v'; lib_nat
end

/-- all restrictions of f over a list of assignments. -/
def rsAllC (k : Nat) (f : AF) : List (List Bool) → List AF × Nat
  | [] => ([], 0)
  | a :: as => ((rsC k a f).1 :: (rsAllC k f as).1, (rsC k a f).2 + (rsAllC k f as).2)

theorem rsAll_val (k : Nat) (f : AF) : ∀ as, (rsAllC k f as).1 = LibAccFqRounds.mapL (fun a => rs k a f) as
  | [] => rfl
  | a :: as => by
    show (rsC k a f).1 :: (rsAllC k f as).1 = rs k a f :: LibAccFqRounds.mapL (fun a => rs k a f) as
    rw [rsC_val, rsAll_val k f as]

theorem rsAll_cnt (k : Nat) (f : AF) : ∀ as, (rsAllC k f as).2 = as.length * (szA f + (k + 2) * lvA f)
  | [] => (Nat.zero_mul _).symm
  | a :: as => by
    show (rsC k a f).2 + (rsAllC k f as).2 = (as.length + 1) * (szA f + (k + 2) * lvA f)
    rw [rsC_cnt, rsAll_cnt k f as]; generalize szA f + (k + 2) * lvA f = c; generalize as.length = m; lib_nat

/-- **The counted orRest.** -/
def orRestC (k : Nat) (f : AF) : AF × Nat :=
  (.orG (toAFL (rsAllC k f (allBits k)).1), (rsAllC k f (allBits k)).2 + 1)

theorem orRestC_val (k : Nat) (f : AF) : (orRestC k f).1 = orRest k f := by
  show AF.orG (toAFL (rsAllC k f (allBits k)).1) = AF.orG (toAFL (LibAccFqRounds.mapL (fun a => rs k a f) (allBits k)))
  rw [rsAll_val]

theorem orRestC_cnt (k : Nat) (f : AF) : (orRestC k f).2 = 2 ^ k * (szA f + (k + 2) * lvA f) + 1 := by
  show (rsAllC k f (allBits k)).2 + 1 = _
  rw [rsAll_cnt, len_allBits]

/-- counted allLtB. -/
def allLtC (n : Nat) : List Nat → Bool × Nat
  | [] => (true, 0)
  | j :: ms => (Nat.blt j n && (allLtC n ms).1, (allLtC n ms).2 + 1)

theorem allLtC_val (n : Nat) : ∀ ms, (allLtC n ms).1 = allLtB n ms
  | [] => rfl
  | j :: ms => by show (Nat.blt j n && (allLtC n ms).1) = (Nat.blt j n && allLtB n ms); rw [allLtC_val n ms]

/-- counted prune. -/
def pruneC (n : Nat) : List (List Nat) → List (List Nat) × Nat
  | [] => ([], 0)
  | ms :: L => match (allLtC n ms).1 with
    | true => (ms :: (pruneC n L).1, (pruneC n L).2 + ms.length + 1)
    | false => ((pruneC n L).1, (pruneC n L).2 + ms.length + 1)

def cellsP : List (List Nat) → Nat
  | [] => 0
  | ms :: L => cellsP L + ms.length + 1

theorem pruneC_val (n : Nat) : ∀ L, (pruneC n L).1 = prune n L
  | [] => rfl
  | ms :: L => by
    show (match (allLtC n ms).1 with
      | true => (ms :: (pruneC n L).1, (pruneC n L).2 + ms.length + 1)
      | false => ((pruneC n L).1, (pruneC n L).2 + ms.length + 1)).1 =
      (match allLtB n ms with | true => ms :: prune n L | false => prune n L)
    rw [allLtC_val]
    cases allLtB n ms with
    | true => show ms :: (pruneC n L).1 = ms :: prune n L; rw [pruneC_val n L]
    | false => exact pruneC_val n L

theorem pruneC_cnt (n : Nat) : ∀ L, (pruneC n L).2 = cellsP L
  | [] => rfl
  | ms :: L => by
    show (match (allLtC n ms).1 with
      | true => (ms :: (pruneC n L).1, (pruneC n L).2 + ms.length + 1)
      | false => ((pruneC n L).1, (pruneC n L).2 + ms.length + 1)).2 = cellsP L + ms.length + 1
    cases (allLtC n ms).1 with
    | true => show (pruneC n L).2 + ms.length + 1 = _; rw [pruneC_cnt n L]
    | false => show (pruneC n L).2 + ms.length + 1 = _; rw [pruneC_cnt n L]

/-- every term has at most W variables. -/
def AllLen (W : Nat) : List (List Nat) → Prop
  | [] => True
  | ms :: L => ms.length ≤ W ∧ AllLen W L

theorem cellsP_le (W : Nat) : ∀ L, AllLen W L → cellsP L ≤ L.length * (W + 1)
  | [] => fun _ => Nat.zero_le _
  | ms :: L => fun h => by
    show cellsP L + ms.length + 1 ≤ (L.length + 1) * (W + 1)
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (cellsP_le W L h.2) h.1) 1) (Nat.le_of_eq (Nat.add_assoc _ _ _))

end LibAccSatCostB23

#print axioms LibAccSatCostB23.rsC_val
#print axioms LibAccSatCostB23.rsLC_val
#print axioms LibAccSatCostB23.rsC_cnt
#print axioms LibAccSatCostB23.rsLC_cnt
#print axioms LibAccSatCostB23.rsAll_val
#print axioms LibAccSatCostB23.rsAll_cnt
#print axioms LibAccSatCostB23.orRestC_val
#print axioms LibAccSatCostB23.orRestC_cnt
#print axioms LibAccSatCostB23.allLtC_val
#print axioms LibAccSatCostB23.pruneC_val
#print axioms LibAccSatCostB23.pruneC_cnt
#print axioms LibAccSatCostB23.cellsP_le
