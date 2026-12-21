/-
  lib/acc/AccLDecodeCost.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: step count of the
  decoding search. findLC pC ws runs an instrumented test pC (value, steps) along ws until the first accepted member;
  its value is findL of the values (findLC_fst) and its steps are at most |ws|·(P + 1) when every step count of pC
  is at most P (findLC_snd); on cube n this is 2^n·(P + 1) (findLC_cube).
    findLC, findLC_fst, findLC_snd, findLC_cube
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLDecode

namespace LibAccLDecodeCost
open LibAccLDecode LibAccScan LibAccEwSplit LibAccEwAvg

def findLC (pC : List Bool → Bool × Nat) : List (List Bool) → Option (List Bool) × Nat
  | [] => (none, 0)
  | w :: ws => match (pC w).1 with
    | true => (some w, (pC w).2 + 1)
    | false => ((findLC pC ws).1, (pC w).2 + 1 + (findLC pC ws).2)

theorem findLC_fst (pC : List Bool → Bool × Nat) : ∀ ws : List (List Bool),
    (findLC pC ws).1 = findL (fun w => (pC w).1) ws
  | [] => rfl
  | w :: ws => by
    show (match (pC w).1 with
      | true => (some w, (pC w).2 + 1)
      | false => ((findLC pC ws).1, (pC w).2 + 1 + (findLC pC ws).2)).1 =
      (match (pC w).1 with | true => some w | false => findL (fun w => (pC w).1) ws)
    cases (pC w).1 with
    | true => rfl
    | false => exact findLC_fst pC ws

theorem findLC_snd (pC : List Bool → Bool × Nat) (P : Nat) (hP : ∀ w, (pC w).2 ≤ P) :
    ∀ ws : List (List Bool), (findLC pC ws).2 ≤ ws.length * (P + 1)
  | [] => Nat.le_of_eq (Nat.zero_mul _).symm
  | w :: ws => by
    have e : (ws.length + 1) * (P + 1) = (P + 1) + ws.length * (P + 1) := by
      generalize ws.length = l; generalize P + 1 = X; lib_nat
    show (match (pC w).1 with
      | true => (some w, (pC w).2 + 1)
      | false => ((findLC pC ws).1, (pC w).2 + 1 + (findLC pC ws).2)).2 ≤ (ws.length + 1) * (P + 1)
    rw [e]
    cases (pC w).1 with
    | true => exact Nat.le_trans (Nat.add_le_add_right (hP w) 1) (Nat.le_add_right _ _)
    | false => exact Nat.add_le_add (Nat.add_le_add_right (hP w) 1) (findLC_snd pC P hP ws)

theorem findLC_cube (pC : List Bool → Bool × Nat) (P n : Nat) (hP : ∀ w, (pC w).2 ≤ P) :
    (findLC pC (cube n)).1 = findL (fun w => (pC w).1) (cube n) ∧ (findLC pC (cube n)).2 ≤ 2 ^ n * (P + 1) := by
  refine ⟨findLC_fst pC (cube n), ?_⟩
  have h := findLC_snd pC P hP (cube n)
  rw [LibAccEwAvg.len_cube] at h
  exact h

end LibAccLDecodeCost

#print axioms LibAccLDecodeCost.findLC_fst
#print axioms LibAccLDecodeCost.findLC_snd
#print axioms LibAccLDecodeCost.findLC_cube
