/-
  ym/RungSplit — T45, G78l-a: splitting the fast rung check CgFast.rungsLUF into index ranges, so that one rung
  certificate can be kernel-checked in several small `decide` stages (one stage per file).
    stepF N        the single check of rungsLUF at index N + 1
    rangeF a n     the checks at indices a+1 … a+n
    lu_split       rungsLUF (a + n) = (rungsLUF a && rangeF a n)
    range_split    rangeF a (n + m) = (rangeF a n && rangeF (a + n) m)
    lu_of_ranges   rangeF 0 n = true ⇒ rungsLUF n = true
    range_join     rangeF a n = true → rangeF (a + n) m = true → rangeF a (n + m) = true
  Lean 4 core only, no axioms.
-/
import ym.CgFast

namespace RungSplit

open CgFast

/-- the check of rungsLUF at index N + 1 -/
def stepF (Hlo Hup K2 : List Nat) (Mlo Mup e N : Nat) : Bool :=
  Nat.ble ((cgcF (ZNF Hup Mup) (ZNF Hup Mup) (N + 1) + e) ^ 4 * (N + 1) ^ 3 * HeatLadder.coN K2 N)
    (cgcF (ZNF Hlo Mlo) (ZNF Hlo Mlo) N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1))

/-- the checks at indices a+1 … a+n -/
def rangeF (Hlo Hup K2 : List Nat) (Mlo Mup e a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => rangeF Hlo Hup K2 Mlo Mup e a n && stepF Hlo Hup K2 Mlo Mup e (a + n)

theorem and_true' (b : Bool) : (b && true) = b := by cases b <;> rfl

theorem and_assoc' (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by cases a <;> cases b <;> cases c <;> rfl

theorem lu_split (Hlo Hup K2 : List Nat) (Mlo Mup e a : Nat) : ∀ n,
    rungsLUF Hlo Hup K2 Mlo Mup e (a + n) = (rungsLUF Hlo Hup K2 Mlo Mup e a && rangeF Hlo Hup K2 Mlo Mup e a n)
  | 0 => (and_true' _).symm
  | n + 1 => by
    show (rungsLUF Hlo Hup K2 Mlo Mup e (a + n) && stepF Hlo Hup K2 Mlo Mup e (a + n))
      = (rungsLUF Hlo Hup K2 Mlo Mup e a && (rangeF Hlo Hup K2 Mlo Mup e a n && stepF Hlo Hup K2 Mlo Mup e (a + n)))
    rw [lu_split Hlo Hup K2 Mlo Mup e a n, and_assoc']

theorem range_split (Hlo Hup K2 : List Nat) (Mlo Mup e a n : Nat) : ∀ m,
    rangeF Hlo Hup K2 Mlo Mup e a (n + m) = (rangeF Hlo Hup K2 Mlo Mup e a n && rangeF Hlo Hup K2 Mlo Mup e (a + n) m)
  | 0 => (and_true' _).symm
  | m + 1 => by
    show (rangeF Hlo Hup K2 Mlo Mup e a (n + m) && stepF Hlo Hup K2 Mlo Mup e (a + (n + m)))
      = (rangeF Hlo Hup K2 Mlo Mup e a n && (rangeF Hlo Hup K2 Mlo Mup e (a + n) m && stepF Hlo Hup K2 Mlo Mup e (a + n + m)))
    rw [range_split Hlo Hup K2 Mlo Mup e a n m, and_assoc', show a + (n + m) = a + n + m by lib_nat]

theorem lu_of_ranges (Hlo Hup K2 : List Nat) (Mlo Mup e n : Nat) (h : rangeF Hlo Hup K2 Mlo Mup e 0 n = true) :
    rungsLUF Hlo Hup K2 Mlo Mup e n = true := by
  have s := lu_split Hlo Hup K2 Mlo Mup e 0 n
  rw [Nat.zero_add] at s
  rw [s, h]
  rfl

theorem range_join (Hlo Hup K2 : List Nat) (Mlo Mup e a n m : Nat)
    (h1 : rangeF Hlo Hup K2 Mlo Mup e a n = true) (h2 : rangeF Hlo Hup K2 Mlo Mup e (a + n) m = true) :
    rangeF Hlo Hup K2 Mlo Mup e a (n + m) = true := by
  rw [range_split, h1, h2]
  rfl


/-! ### the same with the Z lists given as literals (ZNF computed once, checked separately) -/

/-- the check at index N + 1 with given Z lists -/
def stepZ (ZL ZU K2 : List Nat) (e N : Nat) : Bool :=
  Nat.ble ((cgcF ZU ZU (N + 1) + e) ^ 4 * (N + 1) ^ 3 * HeatLadder.coN K2 N)
    (cgcF ZL ZL N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1))

def rangeZ (ZL ZU K2 : List Nat) (e a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => rangeZ ZL ZU K2 e a n && stepZ ZL ZU K2 e (a + n)

theorem rangeF_Z (Hlo Hup K2 : List Nat) (Mlo Mup e a : Nat) : ∀ n,
    rangeF Hlo Hup K2 Mlo Mup e a n = rangeZ (ZNF Hlo Mlo) (ZNF Hup Mup) K2 e a n
  | 0 => rfl
  | n + 1 => by
    show (rangeF Hlo Hup K2 Mlo Mup e a n && stepF Hlo Hup K2 Mlo Mup e (a + n))
      = (rangeZ (ZNF Hlo Mlo) (ZNF Hup Mup) K2 e a n && stepZ (ZNF Hlo Mlo) (ZNF Hup Mup) K2 e (a + n))
    rw [rangeF_Z Hlo Hup K2 Mlo Mup e a n]
    rfl

theorem rangeZ_split (ZL ZU K2 : List Nat) (e a n : Nat) : ∀ m,
    rangeZ ZL ZU K2 e a (n + m) = (rangeZ ZL ZU K2 e a n && rangeZ ZL ZU K2 e (a + n) m)
  | 0 => (and_true' _).symm
  | m + 1 => by
    show (rangeZ ZL ZU K2 e a (n + m) && stepZ ZL ZU K2 e (a + (n + m)))
      = (rangeZ ZL ZU K2 e a n && (rangeZ ZL ZU K2 e (a + n) m && stepZ ZL ZU K2 e (a + n + m)))
    rw [rangeZ_split ZL ZU K2 e a n m, and_assoc', show a + (n + m) = a + n + m by lib_nat]

theorem rangeZ_join (ZL ZU K2 : List Nat) (e a n m : Nat)
    (h1 : rangeZ ZL ZU K2 e a n = true) (h2 : rangeZ ZL ZU K2 e (a + n) m = true) :
    rangeZ ZL ZU K2 e a (n + m) = true := by
  rw [rangeZ_split, h1, h2]
  rfl

/-- **rungsLUF from the Z-literal stages** -/
theorem lu_of_rangesZ (Hlo Hup K2 ZL ZU : List Nat) (Mlo Mup e n : Nat)
    (hL : ZNF Hlo Mlo = ZL) (hU : ZNF Hup Mup = ZU) (h : rangeZ ZL ZU K2 e 0 n = true) :
    rungsLUF Hlo Hup K2 Mlo Mup e n = true := by
  apply lu_of_ranges
  rw [rangeF_Z, hL, hU]
  exact h

end RungSplit

#print axioms RungSplit.and_true'
#print axioms RungSplit.and_assoc'
#print axioms RungSplit.lu_split
#print axioms RungSplit.range_split
#print axioms RungSplit.lu_of_ranges
#print axioms RungSplit.range_join
#print axioms RungSplit.rangeF_Z
#print axioms RungSplit.rangeZ_split
#print axioms RungSplit.rangeZ_join
#print axioms RungSplit.lu_of_rangesZ
