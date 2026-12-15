/-
  T330 piece 1551. found/Pnp1551 -- loading the accepting pc (route (a)-2, PNP_MAP note 91 progress
  184, step (c2-d)): OnesK q o u a places a instructions push u true at o .. o + a - 1, so the
  accepting pc a, a constant of the machine, is put in unary into the register u (ones_run: from u
  empty the run of a steps reaches o + a with u = onesL a and every other register kept). This is the
  load before the pc compare PcEqAt (Pnp1501) of the acceptance test (acc_sound, Pnp1550).

  OnesK; ones_cons, ones_run.
    * ones_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1536
import found.Pnp779

namespace Found.Pnp1551

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp779 (onesL)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push)

/-- a pushes of a one into u from o on. -/
def OnesK (q : List IIns) (o u a : Nat) : Prop :=
  forall i, i < a -> inthI q (o + i) = some (.base (.push u true))

theorem ones_cons : forall a : Nat, true :: onesL a = onesL (a + 1)
  | _ => rfl

/-- The run of the pushes. -/
theorem ones_run (xs : List (List Bool)) (q : List IIns) (u : Nat) :
    forall (a o : Nat), OnesK q o u a -> forall (l : List Bool) (x : Nat -> List Bool), x u = l ->
      Exists fun y => IRuns xs q a o x (o + a) y /\ y u = onesL a ++ l /\
        forall i, Nat.beq i u = false -> y i = x i
  | 0, o, _, l, x, hu => ⟨x, ⟨rfl, fun _ => rfl⟩, hu, fun _ _ => rfl⟩
  | a + 1, o, he, l, x, hu => by
    have R0 := irun1_push xs q o u true (by have t := he 0 (Nat.succ_pos a); exact t) x
    have he' : OnesK q (o + 1) u a := fun i hi => by
      have t := he (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.add_assoc o 1 i, Nat.add_comm 1 i]
      exact t
    have u1 : upd x u (true :: x u) u = true :: l := by rw [upd_same, hu]
    obtain ⟨y, R, yu, fr⟩ := ones_run xs q u a (o + 1) he' (true :: l) _ u1
    refine ⟨y, ?_, ?_, fun i iu => (fr i iu).trans (upd_other x u i _ iu)⟩
    · have t := iruns_seq xs q 1 a o (o + 1) (o + 1 + a) _ _ _ R0 R
      rw [Nat.add_comm 1 a, Nat.add_assoc o 1 a, Nat.add_comm 1 a] at t
      exact t
    · rw [yu]
      show onesL a ++ true :: l = true :: (onesL a ++ l)
      exact (ones_mid a l)
where
  ones_mid : forall (a : Nat) (l : List Bool), onesL a ++ true :: l = true :: (onesL a ++ l)
    | 0, _ => rfl
    | a + 1, l => by
      show true :: (onesL a ++ true :: l) = true :: true :: (onesL a ++ l)
      rw [ones_mid a l]

end Found.Pnp1551

#print axioms Found.Pnp1551.ones_cons
#print axioms Found.Pnp1551.ones_run
