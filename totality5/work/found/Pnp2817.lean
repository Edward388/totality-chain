/-
  T330 piece 2817. found/Pnp2817 -- W53s attack (q), step q-2: the period of a gate is read off its six values.
  A period-6 gate function F has period 2 exactly when F 0 = F 2 = F 4 and F 1 = F 3 = F 5 (per2_of_vals), and
  period 3 exactly when F 0 = F 3, F 1 = F 4 and F 2 = F 5 (per3_of_vals). Both checks are boolean tests on six
  values (chk2, chk3), so every gate of a list falls in one of three decidable classes: period 2, period 3, or full
  period 6. zs_nsep_mix (Pnp2815) then asks one Z_2 condition for the first class, one Z_3 condition for the second
  and one Z_6 condition for the third.
    * chk2, chk3, per_red, per2_of_vals, per3_of_vals, per2_of_chk, per3_of_chk.
  CIC dependence: none.
-/
import found.Pnp2816
namespace Found.Pnp2817
set_option autoImplicit false
open LibMod (md)

def chk2 (F : Nat -> Bool) : Bool := (F 0 == F 2) && (F 2 == F 4) && (F 1 == F 3) && (F 3 == F 5)
def chk3 (F : Nat -> Bool) : Bool := (F 0 == F 3) && (F 1 == F 4) && (F 2 == F 5)

theorem beq_eq (a b : Bool) (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact nomatch h

theorem per_red (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v) (v : Nat) : F v = F (md 6 v) :=
  Found.Pnp2661.per_md 6 F hp v

/-- **Period 2 from the six values.** -/
theorem per2_of_vals (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v)
    (h02 : F 0 = F 2) (h24 : F 2 = F 4) (h13 : F 1 = F 3) (h35 : F 3 = F 5) : forall v, F (v + 2) = F v := by
  intro v
  rw [per_red F hp (v + 2), per_red F hp v]
  have hl := LibMod.md_lt Found.Pnp2678.six_pos v
  have e : md 6 (v + 2) = md 6 (md 6 v + 2) := by
    rw [LibMod.md_add (hn := Found.Pnp2678.six_pos) v 2, LibMod.md_add (hn := Found.Pnp2678.six_pos) (md 6 v) 2,
      LibMod.md_md Found.Pnp2678.six_pos v]
  rw [e]
  generalize md 6 v = r at hl
  obtain e0|e0|e0|e0|e0|e0 := Found.Pnp2659.lt6 r hl <;> subst e0
  · exact h02.symm
  · exact h13.symm
  · exact h24.symm
  · exact h35.symm
  · exact h02.trans h24
  · exact h13.trans h35

/-- **Period 3 from the six values.** -/
theorem per3_of_vals (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v)
    (h03 : F 0 = F 3) (h14 : F 1 = F 4) (h25 : F 2 = F 5) : forall v, F (v + 3) = F v := by
  intro v
  rw [per_red F hp (v + 3), per_red F hp v]
  have hl := LibMod.md_lt Found.Pnp2678.six_pos v
  have e : md 6 (v + 3) = md 6 (md 6 v + 3) := by
    rw [LibMod.md_add (hn := Found.Pnp2678.six_pos) v 3, LibMod.md_add (hn := Found.Pnp2678.six_pos) (md 6 v) 3,
      LibMod.md_md Found.Pnp2678.six_pos v]
  rw [e]
  generalize md 6 v = r at hl
  obtain e0|e0|e0|e0|e0|e0 := Found.Pnp2659.lt6 r hl <;> subst e0
  · exact h03.symm
  · exact h14.symm
  · exact h25.symm
  · exact h03
  · exact h14
  · exact h25

theorem per2_of_chk (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v) (h : chk2 F = true) : forall v, F (v + 2) = F v := by
  unfold chk2 at h
  generalize e1 : (F 0 == F 2) = a at h
  generalize e2 : (F 2 == F 4) = b at h
  generalize e3 : (F 1 == F 3) = c at h
  generalize e4 : (F 3 == F 5) = d at h
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact per2_of_vals F hp (beq_eq _ _ e1) (beq_eq _ _ e2) (beq_eq _ _ e3) (beq_eq _ _ e4) | cases h

theorem per3_of_chk (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v) (h : chk3 F = true) : forall v, F (v + 3) = F v := by
  unfold chk3 at h
  generalize e1 : (F 0 == F 3) = a at h
  generalize e2 : (F 1 == F 4) = b at h
  generalize e3 : (F 2 == F 5) = c at h
  cases a <;> cases b <;> cases c <;> first | exact per3_of_vals F hp (beq_eq _ _ e1) (beq_eq _ _ e2) (beq_eq _ _ e3) | cases h

end Found.Pnp2817

#print axioms Found.Pnp2817.beq_eq
#print axioms Found.Pnp2817.per_red
#print axioms Found.Pnp2817.per2_of_vals
#print axioms Found.Pnp2817.per3_of_vals
#print axioms Found.Pnp2817.per2_of_chk
#print axioms Found.Pnp2817.per3_of_chk
