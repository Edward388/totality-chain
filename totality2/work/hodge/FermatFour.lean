/-
  hodge/FermatFour.lean — T41 cycle 16: m = 4 (paired, every dimension) and m = 6 (not paired).

  Lean 4 core plus hodge/FermatFull. Certificates and witnesses by rfl.

    certF4_0, paired_char_4   X_4^n, every n: #{a_i = 1} = #{a_i = 3} for every Hodge character
                              (the residue 2 is its own negative): with FermatFull/FermatPrimes2,
                              Ran's range "m prime or m = 4" is covered for m ≤ 47.
    units6, hodge6, not_paired6
                              X_6^2: the exponent list [1, 3, 4, 4] satisfies Shioda's condition for
                              both units t = 1, 5 but #{a_i = 1} = 1 ≠ 0 = #{a_i = 5}: for m = 6 the
                              Hodge classes are not spanned by linear subspaces (the standard
                              character of NUMERIC_HODGE.txt; algebraic by Lefschetz (1,1), n = 2).
-/
import hodge.FermatFull

namespace FermatFour
open FTAChain FrobChain FermatPrime FermatFull

theorem certF4_0 : certF 4 0 2 [-1, 0, 0] = true := rfl

/-- X_4^n, every n: Hodge characters are paired. -/
theorem paired_char_4 (a : List Nat) (hin : AllIn 3 a) (h : HodgeList 4 a) : cnt 1 a = cnt 3 a :=
  pair_one 4 0 2 [-1, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl) certF4_0 a hin h

theorem units6 : units 6 = [1, 5] := rfl

theorem hodge6 : HodgeList 6 [1, 3, 4, 4] := by
  intro t ht
  rw [units6] at ht
  cases ht with
  | head => rfl
  | tail _ ht =>
    cases ht with
    | head => rfl
    | tail _ ht => cases ht

theorem not_paired6 : cnt 1 [1, 3, 4, 4] = 1 ∧ cnt 5 [1, 3, 4, 4] = 0 := ⟨rfl, rfl⟩

end FermatFour

#print axioms FermatFour.certF4_0
#print axioms FermatFour.paired_char_4
#print axioms FermatFour.units6
#print axioms FermatFour.hodge6
#print axioms FermatFour.not_paired6
