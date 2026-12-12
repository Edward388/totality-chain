/-
  T330 piece 936. found/Pnp936 -- the register map of the pc stage (route (a)-2, route R1: the pc
  stage of Pnp885 uses the log registers of Pnp927 and three more: the expected pc Ex = 26, the
  spare u = 27 and the pc register a = 0, with the record counter K = 18; all its distinctness
  conditions hold by computation).

  avoid_cs2: a field register avoids every list whose entries are below 20 or above 24. um_sregs:
  the conditions SRegs of Pnp885 for this map.
    * avoid_cs2, lo, hi, mem_cases, cs_avoid_list, um_kregs, um_sregs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp885
import found.Pnp933

namespace Found.Pnp936

open Found.Pnp849 (Fresh)
open Found.Pnp877 (KRegs)
open Found.Pnp879 (Avoid)
open Found.Pnp885 (SRegs)
open Found.Pnp927 (cs20 ne_beq f20 cs_hd um_dist)
open Found.Pnp933 (fresh_hi)

theorem avoid_cs2 (m : Nat) (hm : m < 5) (l : List Nat) (h : forall r, r ∈ l -> r < 20 \/ 24 < r) :
    Avoid (cs20 m) l := by
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    refine ⟨ne_beq (20 + m) a (fun e => ?_), ih (fun r hr => h r (List.Mem.tail a hr))⟩
    cases h a (List.Mem.head l) with
    | inl ha =>
      rw [← e] at ha
      exact Nat.lt_irrefl 20 (Nat.lt_of_le_of_lt (Nat.le_add_right 20 m) ha)
    | inr ha =>
      rw [← e] at ha
      have h2 : 20 + m < 25 := Nat.add_lt_add_left hm 20
      exact Nat.lt_irrefl (20 + m) (Nat.lt_of_lt_of_le h2 ha)

theorem lo (r : Nat) (h : Nat.ble (r + 1) 20 = true) : r < 20 \/ 24 < r := Or.inl (Nat.le_of_ble_eq_true h)
theorem hi (r : Nat) (h : Nat.ble 25 r = true) : r < 20 \/ 24 < r := Or.inr (Nat.le_of_ble_eq_true h)

/-- Membership in a list of numerals, entry by entry. -/
theorem mem_cases {r : Nat} {a : Nat} {l : List Nat} (h : r ∈ a :: l) : r = a \/ r ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem cs_avoid_list (m : Nat) (hm : m < 5) :
    Avoid (cs20 m) [1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 0] := by
  apply avoid_cs2 m hm
  intro r hr
  cases mem_cases hr with
  | inl e => rw [e]; exact lo 1 rfl
  | inr hr => cases mem_cases hr with
    | inl e => rw [e]; exact lo 2 rfl
    | inr hr => cases mem_cases hr with
      | inl e => rw [e]; exact lo 3 rfl
      | inr hr => cases mem_cases hr with
        | inl e => rw [e]; exact lo 4 rfl
        | inr hr => cases mem_cases hr with
          | inl e => rw [e]; exact lo 5 rfl
          | inr hr => cases mem_cases hr with
            | inl e => rw [e]; exact lo 6 rfl
            | inr hr => cases mem_cases hr with
              | inl e => rw [e]; exact lo 7 rfl
              | inr hr => cases mem_cases hr with
                | inl e => rw [e]; exact lo 8 rfl
                | inr hr => cases mem_cases hr with
                  | inl e => rw [e]; exact hi 26 rfl
                  | inr hr => cases mem_cases hr with
                    | inl e => rw [e]; exact hi 27 rfl
                    | inr hr => cases mem_cases hr with
                      | inl e => rw [e]; exact lo 0 rfl
                      | inr hr => cases hr

theorem um_kregs : KRegs 9 7 cs20 8 0 26 12 :=
  ⟨rfl, f20 9 rfl 5, f20 7 rfl 5, cs_hd 5, f20 8 rfl 5, f20 0 rfl 5, fresh_hi 26 (Nat.le_of_ble_eq_true rfl),
    f20 12 rfl 5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem um_sregs : SRegs 1 2 3 4 5 6 7 8 26 27 0 9 10 11 12 18 cs20 := by
  refine ⟨um_dist, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, ?_, um_kregs, f20 10 rfl 5, f20 11 rfl 5,
    ⟨rfl, rfl, True.intro⟩, ⟨rfl, rfl, True.intro⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 1 rfl 5⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 2 rfl 5⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 3 rfl 5⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 4 rfl 5⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 5 rfl 5⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 6 rfl 5⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, fresh_hi 27 (Nat.le_of_ble_eq_true rfl)⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    fun m hm => cs_avoid_list m hm,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, f20 18 rfl 5⟩
  constructor <;> rfl

end Found.Pnp936

#print axioms Found.Pnp936.avoid_cs2
#print axioms Found.Pnp936.lo
#print axioms Found.Pnp936.hi
#print axioms Found.Pnp936.mem_cases
#print axioms Found.Pnp936.cs_avoid_list
#print axioms Found.Pnp936.um_kregs
#print axioms Found.Pnp936.um_sregs
