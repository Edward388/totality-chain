/-
  T330 piece 239. found/Pnp239 -- the register machine on data (route W, W3 step U1: the step
  of a universal interpreter as a function of finite data).

  Registers as a finite list rs (register i is the i-th entry, empty past the end); a state is
  (pc, rs). stepD and runD act on such states and agree with Pnp20.step and Pnp20.run:
    * nthR, updL, nth_upd: reading and updating a register list agree with Pnp20.upd;
    * execD, stepD, runD, toC: the data machine and the configuration of a state;
    * step_toC: Eqv (step P (toC s)) (toC (stepD P s));
    * run_toC: Eqv (run P n (toC s)) (toC (runD P n s)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20

namespace Found.Pnp239

open Found.Pnp20 (Ins Cfg selR upd nthI popTo exec step run Eqv run_eqv)

def nthR : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | v :: _, 0 => v
  | _ :: rs, i + 1 => nthR rs i

def updL : List (List Bool) -> Nat -> List Bool -> List (List Bool)
  | [], 0, v => [v]
  | [], r + 1, v => [] :: updL [] r v
  | _ :: rs, 0, v => v :: rs
  | w :: rs, r + 1, v => w :: updL rs r v

theorem nth_upd : forall (rs : List (List Bool)) (r : Nat) (v : List Bool) (i : Nat),
    nthR (updL rs r v) i = upd (nthR rs) r v i
  | [], 0, _, 0 => rfl
  | [], 0, _, _ + 1 => rfl
  | [], _ + 1, _, 0 => rfl
  | [], r + 1, v, i + 1 => nth_upd [] r v i
  | _ :: _, 0, _, 0 => rfl
  | _ :: _, 0, _, _ + 1 => rfl
  | _ :: _, _ + 1, _, 0 => rfl
  | _ :: rs, r + 1, v, i + 1 => nth_upd rs r v i

abbrev St := Nat × List (List Bool)

def popD (rs : List (List Bool)) (r e z o : Nat) : List Bool -> St
  | [] => (e, rs)
  | false :: t => (z, updL rs r t)
  | true :: t => (o, updL rs r t)

def execD (s : St) : Option Ins -> St
  | none => s
  | some (.push r b) => (s.1 + 1, updL s.2 r (b :: nthR s.2 r))
  | some (.pop r e z o) => popD s.2 r e z o (nthR s.2 r)
  | some (.jmp l) => (l, s.2)

def stepD (P : List Ins) (s : St) : St := execD s (nthI P s.1)

def runD (P : List Ins) : Nat -> St -> St
  | 0, s => s
  | n + 1, s => runD P n (stepD P s)

def toC (s : St) : Cfg := Cfg.mk s.1 (nthR s.2)

theorem step_toC (P : List Ins) (s : St) : Eqv (step P (toC s)) (toC (stepD P s)) := by
  cases s with
  | mk pc rs =>
    show Eqv (exec (Cfg.mk pc (nthR rs)) (nthI P pc)) (toC (execD (pc, rs) (nthI P pc)))
    cases nthI P pc with
    | none => exact And.intro rfl (fun _ => rfl)
    | some ins =>
      cases ins with
      | push r b => exact And.intro rfl (fun i => (nth_upd rs r _ i).symm)
      | pop r e z o =>
        show Eqv (popTo (Cfg.mk pc (nthR rs)) r e z o (nthR rs r)) (toC (popD rs r e z o (nthR rs r)))
        cases nthR rs r with
        | nil => exact And.intro rfl (fun _ => rfl)
        | cons b t =>
          cases b with
          | false => exact And.intro rfl (fun i => (nth_upd rs r t i).symm)
          | true => exact And.intro rfl (fun i => (nth_upd rs r t i).symm)
      | jmp l => exact And.intro rfl (fun _ => rfl)

theorem eqv_trans (a b c : Cfg) (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c :=
  And.intro (h1.1.trans h2.1) (fun i => (h1.2 i).trans (h2.2 i))

theorem run_toC (P : List Ins) : forall (n : Nat) (s : St), Eqv (run P n (toC s)) (toC (runD P n s)) := by
  intro n
  induction n with
  | zero => intro s; exact And.intro rfl (fun _ => rfl)
  | succ n ih =>
    intro s
    exact eqv_trans _ _ _ (run_eqv P n _ _ (step_toC P s)) (ih (stepD P s))

end Found.Pnp239

#print axioms Found.Pnp239.nth_upd
#print axioms Found.Pnp239.step_toC
#print axioms Found.Pnp239.eqv_trans
#print axioms Found.Pnp239.run_toC
