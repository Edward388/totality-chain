/-
  T330 piece 2383. found/Pnp2383 -- one bounded field step inside the instruction reader (cell 3, step (S0')).

  chkR m s reads a unary field that is at most m (chkU of Pnp2380 with the pair as result); chkU_eq: every chkU
  continues with what chkR gives. unt_step: the bounded field macro untP 46 47 48 50 51 xL (Pnp2382) placed at o + q,
  started with M = 48 = 1^m and T = 50, U = 51 empty, either reaches its bad exit o + q + 12 + xL (when chkR gives
  none) or reaches its end o + q + 19 with the field moved from 46 to 47 and 48, 50, 51 as before (when chkR gives
  (e, t)), within 4|s| + 8m + 5 steps over the start. le_a2, le_a3 regroup sums.
    * chkR, chkU_eq, UStep, le_a2, le_a3, unt_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2382
import lib.Semi

namespace Found.Pnp2383

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp238 (unC)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2380 (readU bindU chkU)
open Found.Pnp2381 (UntOut)
open Found.Pnp2382 (untP unt_run)

def chkR (m : Nat) (s : List Bool) : Option (Prod Nat (List Bool)) := chkU m s (fun e t => some (e, t))

theorem chkU_eq {a : Type} (m : Nat) (s : List Bool) (f : Nat -> List Bool -> Option a) :
    chkU m s f = (match chkR m s with
      | none => none
      | some (e, t) => f e t) := by
  show (match readU s with
    | none => none
    | some (k, t) => (fun e t => match Nat.ble e m with
      | true => f e t
      | false => none) k t) = (match (match readU s with
        | none => none
        | some (k, t) => (fun e t => match Nat.ble e m with
          | true => some (e, t)
          | false => none) k t) with
      | none => none
      | some (e, t) => f e t)
  cases readU s with
  | none => rfl
  | some v =>
    cases v with
    | mk k t =>
    show (match Nat.ble k m with
      | true => f k t
      | false => none) = (match (match Nat.ble k m with
        | true => some (k, t)
        | false => none) with
      | none => none
      | some (e, t) => f e t)
    cases Nat.ble k m with
    | true => rfl
    | false => rfl

/-- What the bounded field macro does from a state x at o + q. -/
def UStep (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (N pq xL m : Nat) (x : Nat -> List Bool) :
    Option (Prod Nat (List Bool)) -> Prop
  | none => Exists fun M => Exists fun y => M <= N + (7 * m + 2) + (4 * (x 46).length + m + 3) /\
      Runs prog M o0 x0 (pq + 12 + xL) y
  | some (e, t) => Exists fun M => Exists fun y => M <= N + (7 * m + 2) + (4 * (x 46).length + m + 3) /\
      Runs prog M o0 x0 (pq + 19) y /\ y 46 = t /\ y 47 = revApp (unC e) (x 47) /\ y 48 = tr m /\ y 50 = [] /\
      y 51 = [] /\ (forall i, memN i [46, 47, 48, 50, 51] = false -> y i = x i)

theorem le_a2 (M N a b : Nat) (h : M <= N + a + b) : M <= N + (a + b) := by
  rw [← Nat.add_assoc]
  exact h

theorem le_a3 (M N a b c : Nat) (h : M <= N + a + b + c) : M <= N + (a + b + c) := by
  have e : N + (a + b + c) = N + a + b + c := by lib_nat
  rw [e]
  exact h

theorem unt_step (prog : List Ins) (pq xL : Nat) (hf : Frag prog pq (untP 46 47 48 50 51 xL)) (m N o0 : Nat)
    (x0 x : Nat -> List Bool) (h : Runs prog N o0 x0 pq x) (hM : x 48 = tr m) (hT : x 50 = []) (hU : x 51 = []) :
    UStep prog o0 x0 N pq xL m x (chkR m (x 46)) := by
  obtain ⟨y, yM, yU, yA, yB, fy, out⟩ := unt_run prog pq 46 47 48 50 51 xL hf rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl m N o0 x0 x h hM hT hU
  have e8 : N + (4 * m + 1) + (3 * m + 1) = N + (7 * m + 2) := by lib_nat
  rw [e8] at out
  show UStep prog o0 x0 N pq xL m x (match readU (x 46) with
    | none => none
    | some (k, t) => (fun e t => match Nat.ble e m with
      | true => some (e, t)
      | false => none) k t)
  cases hr : readU (x 46) with
  | none =>
    rw [hr] at out
    obtain ⟨M, z, bz, rz⟩ := out
    exact Exists.intro M (Exists.intro z (And.intro (le_a3 _ _ _ _ _ bz) rz))
  | some v =>
    cases v with
    | mk e t =>
    rw [hr] at out
    show UStep prog o0 x0 N pq xL m x (match Nat.ble e m with
      | true => some (e, t)
      | false => none)
    cases hb : Nat.ble e m with
    | false =>
      have out' : UntOut prog o0 x0 (N + (7 * m + 2)) (pq + 12) xL 46 47 50 (x 46).length m y (some (e, t)) := out
      have o2 : match Nat.ble e m with
        | true => _
        | false => Exists fun M => Exists fun y' => M <= N + (7 * m + 2) + 4 * (x 46).length + m + 3 /\
            Runs prog M o0 x0 (pq + 12 + xL) y' := out'
      rw [hb] at o2
      obtain ⟨M, z, bz, rz⟩ := o2
      exact Exists.intro M (Exists.intro z (And.intro (le_a3 _ _ _ _ _ bz) rz))
    | true =>
      have out' : UntOut prog o0 x0 (N + (7 * m + 2)) (pq + 12) xL 46 47 50 (x 46).length m y (some (e, t)) := out
      have o2 : match Nat.ble e m with
        | true => Exists fun M => Exists fun y' => M <= N + (7 * m + 2) + 4 * (x 46).length + m + 3 /\
            Runs prog M o0 x0 (pq + 12 + 7) y' /\ y' 46 = t /\ y' 47 = revApp (unC e) (y 47) /\ y' 50 = [] /\
            (forall i, Nat.beq i 46 = false -> Nat.beq i 47 = false -> Nat.beq i 50 = false -> y' i = y i)
        | false => _ := out'
      rw [hb] at o2
      obtain ⟨M, z, bz, rz, z46, z47, z50, fz⟩ := o2
      refine Exists.intro M (Exists.intro z (And.intro (le_a3 _ _ _ _ _ bz) (And.intro rz (And.intro z46
        (And.intro ?_ (And.intro ?_ (And.intro z50 (And.intro ?_ ?_))))))))
      · rw [z47, yB]
      · rw [fz 48 rfl rfl rfl, yM]
      · rw [fz 51 rfl rfl rfl, yU]
      · intro i hi
        have q0 := memN_false i 46 _ hi
        have q1 := memN_false i 47 _ q0.2
        have q2 := memN_false i 48 _ q1.2
        have q3 := memN_false i 50 _ q2.2
        have q4 := memN_false i 51 _ q3.2
        rw [fz i q0.1 q1.1 q3.1, fy i q2.1 q3.1 q4.1]

end Found.Pnp2383

#print axioms Found.Pnp2383.chkU_eq
#print axioms Found.Pnp2383.le_a2
#print axioms Found.Pnp2383.le_a3
#print axioms Found.Pnp2383.unt_step
