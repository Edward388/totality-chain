/-
  T330 piece 245. found/Pnp245 -- the code from pc on, and well-formed programs (route W, W3
  step U2 (d1): what the universal step reads at pc, and an invariant pc <= |P|).

  For pc < |P| the code encP (dropI pc P) begins with the code of the instruction nthI P pc,
  followed by encP (dropI (pc + 1) P); at pc = |P| it is the terminator 1 1 and there is no
  instruction. A program is well-formed when every jump target is at most |P|; then every step
  keeps pc <= |P| and keeps the length of the register list.
    * nth_split, nth_end;
    * Tgt, WF: jump targets at most |P|;
    * len_updL, step_inv: stepD of a well-formed program keeps pc <= |P| and |rs| when every
      register it names is below |rs| (RegOK).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp242
import found.Pnp239

namespace Found.Pnp245

open Found.Pnp20 (Ins nthI)
open Found.Pnp238 (encI encP)
open Found.Pnp242 (dropI)
open Found.Pnp239 (nthR updL St popD execD stepD)

theorem nth_split : forall (pc : Nat) (P : List Ins), pc < P.length ->
    Exists fun i => nthI P pc = some i /\ encP (dropI pc P) = encI i ++ encP (dropI (pc + 1) P)
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, i :: _, _ => Exists.intro i (And.intro rfl rfl)
  | pc + 1, _ :: P, h => nth_split pc P (Nat.lt_of_succ_lt_succ h)

theorem nth_end : forall P : List Ins, nthI P P.length = none /\ encP (dropI P.length P) = [true, true]
  | [] => And.intro rfl rfl
  | _ :: P => nth_end P

/-- Targets at most B and registers below R. -/
def Tgt (B R : Nat) : Ins -> Prop
  | .push r _ => r < R
  | .pop r e z o => r < R /\ e <= B /\ z <= B /\ o <= B
  | .jmp l => l <= B

def WF (P : List Ins) (R : Nat) : Prop := forall pc i, nthI P pc = some i -> Tgt P.length R i

theorem len_updL : forall (rs : List (List Bool)) (r : Nat) (v : List Bool), r < rs.length -> (updL rs r v).length = rs.length
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: rs, r + 1, v, h => congrArg Nat.succ (len_updL rs r v (Nat.lt_of_succ_lt_succ h))

theorem nth_lt : forall (P : List Ins) (pc : Nat) (i : Ins), nthI P pc = some i -> pc < P.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: P, pc + 1, i, h => Nat.succ_lt_succ (nth_lt P pc i h)

theorem step_inv (P : List Ins) (R : Nat) (hw : WF P R) (s : St) (hpc : s.1 <= P.length) (hR : R <= s.2.length) :
    (stepD P s).1 <= P.length /\ (stepD P s).2.length = s.2.length := by
  cases s with
  | mk pc rs =>
    show (execD (pc, rs) (nthI P pc)).1 <= P.length /\ (execD (pc, rs) (nthI P pc)).2.length = rs.length
    cases hn : nthI P pc with
    | none => exact And.intro hpc rfl
    | some i =>
      have ht := hw pc i hn
      have hlt := nth_lt P pc i hn
      cases i with
      | push r b =>
        have hr : r < rs.length := Nat.lt_of_lt_of_le ht hR
        exact And.intro hlt (len_updL rs r _ hr)
      | pop r e z o =>
        have hr : r < rs.length := Nat.lt_of_lt_of_le ht.1 hR
        show (popD rs r e z o (nthR rs r)).1 <= P.length /\ (popD rs r e z o (nthR rs r)).2.length = rs.length
        cases nthR rs r with
        | nil => exact And.intro ht.2.1 rfl
        | cons b t =>
          cases b with
          | false => exact And.intro ht.2.2.1 (len_updL rs r t hr)
          | true => exact And.intro ht.2.2.2 (len_updL rs r t hr)
      | jmp l => exact And.intro ht rfl

end Found.Pnp245

#print axioms Found.Pnp245.nth_split
#print axioms Found.Pnp245.nth_end
#print axioms Found.Pnp245.len_updL
#print axioms Found.Pnp245.nth_lt
#print axioms Found.Pnp245.step_inv
