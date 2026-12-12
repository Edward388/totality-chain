/-
  ns/ModeCount.lean — T37 cycle 948 (goal G624c, piece 6): the counting function of a set of distinct modes.
  For a duplicate-free list l of modes k ∈ ℤ³ with sup norms nrm k = max(|k₁|, |k₂|, |k₃|):
    cnt_cube   cnt(norms l, j) ≤ (2j + 1)·((2j + 1)·(2j + 1))   for every j,
  i.e. the input of AbelCount.abel_list is bounded by the cube count (CubeCount.count_cube) — the entries of l
  with nrm ≤ j form a duplicate-free sublist inside the cube [−j, j]³.

  Lean 4 core plus ns/CubeCount, ns/AbelCount (cnt); own max and filter (core Nat.max lemmas use propext).
-/
import ns.CubeCount
import ns.AbelCount

namespace ModeCount
open CubeCount AbelCount

def mx (a b : Nat) : Nat := cond (Nat.ble a b) b a

theorem le_mx_left (a b : Nat) : a ≤ mx a b := by
  show a ≤ cond (Nat.ble a b) b a
  cases hb : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true hb
  | false => exact Nat.le_refl a

theorem le_mx_right (a b : Nat) : b ≤ mx a b := by
  show b ≤ cond (Nat.ble a b) b a
  cases hb : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    cases Nat.lt_or_ge a b with
    | inl h => exact absurd (Nat.ble_eq_true_of_le (Nat.le_of_lt h)) (by rw [hb]; exact Bool.noConfusion)
    | inr h => exact h

/-- sup norm |k|_∞ -/
def nrm (k : Mode) : Nat := mx k.1.natAbs (mx k.2.1.natAbs k.2.2.natAbs)

def norms : List Mode → List Nat
  | [] => []
  | k :: l => nrm k :: norms l

/-- the modes with nrm ≤ j -/
def flt (j : Nat) : List Mode → List Mode
  | [] => []
  | k :: l => cond (Nat.ble (nrm k) j) (k :: flt j l) (flt j l)

theorem flt_len (j : Nat) : ∀ (l : List Mode), (flt j l).length = cnt (norms l) j
  | [] => rfl
  | k :: l => by
    show (cond (Nat.ble (nrm k) j) (k :: flt j l) (flt j l)).length = cond (Nat.ble (nrm k) j) (cnt (norms l) j + 1) (cnt (norms l) j)
    cases Nat.ble (nrm k) j with
    | true => show (flt j l).length + 1 = cnt (norms l) j + 1; rw [flt_len j l]
    | false => exact flt_len j l

theorem mem_flt (j : Nat) (x : Mode) : ∀ (l : List Mode), x ∈ flt j l → x ∈ l ∧ nrm x ≤ j
  | [], h => nomatch h
  | k :: l, h => by
    have h' : x ∈ cond (Nat.ble (nrm k) j) (k :: flt j l) (flt j l) := h
    cases hb : Nat.ble (nrm k) j with
    | true =>
      rw [hb] at h'
      cases h' with
      | head => exact ⟨List.Mem.head _, Nat.le_of_ble_eq_true hb⟩
      | tail _ h'' =>
        have r := mem_flt j x l h''
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      rw [hb] at h'
      have r := mem_flt j x l h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem flt_pw (j : Nat) : ∀ (l : List Mode), List.Pairwise (fun a b => a ≠ b) l →
    List.Pairwise (fun a b => a ≠ b) (flt j l)
  | [], _ => List.Pairwise.nil
  | k :: l, hp => by
    cases hp with
    | cons hk hl =>
      show List.Pairwise _ (cond (Nat.ble (nrm k) j) (k :: flt j l) (flt j l))
      cases Nat.ble (nrm k) j with
      | true => exact List.Pairwise.cons (fun y hy => hk y (mem_flt j y l hy).1) (flt_pw j l hl)
      | false => exact flt_pw j l hl

theorem incube (j : Nat) (k : Mode) (h : nrm k ≤ j) : InCube j k :=
  ⟨Nat.le_trans (le_mx_left _ _) h,
   Nat.le_trans (Nat.le_trans (le_mx_left _ _) (le_mx_right _ _)) h,
   Nat.le_trans (Nat.le_trans (le_mx_right _ _) (le_mx_right _ _)) h⟩

theorem cnt_cube (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l) (j : Nat) :
    cnt (norms l) j ≤ (2 * j + 1) * ((2 * j + 1) * (2 * j + 1)) := by
  rw [← flt_len j l]
  exact count_cube j (flt j l) (flt_pw j l hd) (fun k hk => incube j k (mem_flt j k l hk).2)

end ModeCount

#print axioms ModeCount.le_mx_left
#print axioms ModeCount.le_mx_right
#print axioms ModeCount.flt_len
#print axioms ModeCount.cnt_cube
