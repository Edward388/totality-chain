/-
  T330 piece 289. found/Pnp289 -- clamping jump targets (route W, step W4c (2)).

  The track machine stays on cells >= 1 away from home only if every counter it meets names an
  instruction. A register program may jump beyond its end; clamping every target t to
  min (t, n) gives a program whose targets are all <= n (tgt_clamp). A run that stays inside P
  and ends at pc |P| is unchanged by clamping at |P| (clamp_runs, clamp_inside), so the decision
  programs of Pnp280 may be assumed closed.
    * clampN, clampI, clampP, TgtLe;
    * clampN_le, clampN_id, nthI_map_some, nthI_map_none, nthI_lt, len_map, pc_le, tgt_clamp, step_clamp, run_clamp, clamp_runs,
      clamp_inside.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp286

namespace Found.Pnp289

open Found.Pnp12 (selN)
open Found.Pnp20 (Ins Cfg nthI step run popTo exec)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)

def clampN (n t : Nat) : Nat := selN (Nat.ble t n) t n

def clampI (n : Nat) : Ins -> Ins
  | .push r b => .push r b
  | .pop r e z o => .pop r (clampN n e) (clampN n z) (clampN n o)
  | .jmp l => .jmp (clampN n l)

def clampP (n : Nat) (P : List Ins) : List Ins := P.map (clampI n)

/-- Every target of the instruction is at most n. -/
def TgtLe (n : Nat) : Ins -> Prop
  | .push _ _ => True
  | .pop _ e z o => e <= n /\ z <= n /\ o <= n
  | .jmp l => l <= n

theorem clampN_le (n t : Nat) : clampN n t <= n := by
  show selN (Nat.ble t n) t n <= n
  cases h : Nat.ble t n with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl n

theorem clampN_id (n t : Nat) (h : t <= n) : clampN n t = t := by
  show selN (Nat.ble t n) t n = t
  rw [Nat.ble_eq_true_of_le h]
  rfl

theorem nthI_map_some (f : Ins -> Ins) : forall (P : List Ins) (i : Nat) (ins : Ins),
    nthI P i = some ins -> nthI (P.map f) i = some (f ins)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: P, i + 1, ins, h => nthI_map_some f P i ins h

theorem nthI_map_none (f : Ins -> Ins) : forall (P : List Ins) (i : Nat),
    nthI P i = none -> nthI (P.map f) i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => nomatch h
  | _ :: P, i + 1, h => nthI_map_none f P i h

theorem nthI_lt : forall (P : List Ins) (i : Nat) (ins : Ins), nthI P i = some ins -> i < P.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: P, i + 1, ins, h => Nat.succ_lt_succ (nthI_lt P i ins h)

theorem tgt_clamp (n : Nat) (P : List Ins) : forall i ins, nthI (clampP n P) i = some ins -> TgtLe n ins := by
  intro i ins h
  cases hP : nthI P i with
  | none =>
    rw [clampP, nthI_map_none _ P i hP] at h
    cases h
  | some j =>
    rw [clampP, nthI_map_some _ P i j hP] at h
    cases h
    cases j with
    | push r b => exact True.intro
    | pop r e z o => exact And.intro (clampN_le n e) (And.intro (clampN_le n z) (clampN_le n o))
    | jmp l => exact clampN_le n l

/-- One step from a valid counter whose successor counter is at most n is unchanged by clamping. -/
theorem step_clamp (n : Nat) (P : List Ins) (c : Cfg) (ins : Ins) (hi : nthI P c.pc = some ins)
    (hn : (step P c).pc <= n) : step (clampP n P) c = step P c := by
  have e1 : step (clampP n P) c = exec c (some (clampI n ins)) := by
    show exec c (nthI (clampP n P) c.pc) = _
    rw [clampP, nthI_map_some _ P c.pc ins hi]
  have e2 : step P c = exec c (some ins) := by
    show exec c (nthI P c.pc) = _
    rw [hi]
  rw [e2] at hn
  rw [e1, e2]
  cases ins with
  | push r b => rfl
  | jmp l =>
    show Cfg.mk (clampN n l) c.regs = Cfg.mk l c.regs
    rw [clampN_id n l hn]
  | pop r e z o =>
    show popTo c r (clampN n e) (clampN n z) (clampN n o) (c.regs r) = popTo c r e z o (c.regs r)
    have hn' : (popTo c r e z o (c.regs r)).pc <= n := hn
    cases hv : c.regs r with
    | nil =>
      rw [hv] at hn'
      show Cfg.mk (clampN n e) c.regs = Cfg.mk e c.regs
      rw [clampN_id n e hn']
    | cons b t =>
      cases b with
      | false =>
        rw [hv] at hn'
        show Cfg.mk (clampN n z) _ = Cfg.mk z _
        rw [clampN_id n z hn']
      | true =>
        rw [hv] at hn'
        show Cfg.mk (clampN n o) _ = Cfg.mk o _
        rw [clampN_id n o hn']

theorem run_clamp (n : Nat) (P : List Ins) : forall (N : Nat) (c : Cfg),
    (forall m, m < N -> (Exists fun ins => nthI P (run P m c).pc = some ins) /\ (run P (m + 1) c).pc <= n) ->
    run (clampP n P) N c = run P N c
  | 0, _, _ => rfl
  | N + 1, c, h => by
    show run (clampP n P) N (step (clampP n P) c) = run P N (step P c)
    have ⟨ins, hi⟩ := (h 0 (Nat.zero_lt_succ N)).1
    rw [step_clamp n P c ins hi (h 0 (Nat.zero_lt_succ N)).2]
    exact run_clamp n P N (step P c) (fun m hm => h (m + 1) (Nat.succ_lt_succ hm))

theorem len_map (f : Ins -> Ins) : forall P : List Ins, (P.map f).length = P.length
  | [] => rfl
  | _ :: P => congrArg Nat.succ (len_map f P)

theorem pc_le (P : List Ins) (N : Nat) (x : Nat -> List Bool) (y : Nat -> List Bool)
    (hr : Runs P N 0 x P.length y) (hin : Inside P N (Cfg.mk 0 x)) :
    forall m, m < N -> (Exists fun ins => nthI P (run P m (Cfg.mk 0 x)).pc = some ins) /\
      (run P (m + 1) (Cfg.mk 0 x)).pc <= P.length := by
  intro m hm
  refine And.intro (hin m hm) ?_
  cases Nat.lt_or_ge (m + 1) N with
  | inl h1 =>
    have ⟨ins, hi⟩ := hin (m + 1) h1
    exact Nat.le_of_lt (nthI_lt P _ ins hi)
  | inr h1 =>
    have e : m + 1 = N := Nat.le_antisymm hm h1
    rw [e, hr.1]
    exact Nat.le_refl _

theorem clamp_runs (P : List Ins) (N : Nat) (x y : Nat -> List Bool)
    (hr : Runs P N 0 x P.length y) (hin : Inside P N (Cfg.mk 0 x)) :
    Runs (clampP P.length P) N 0 x (clampP P.length P).length y := by
  have e := run_clamp P.length P N (Cfg.mk 0 x) (pc_le P N x y hr hin)
  have el : (clampP P.length P).length = P.length := len_map _ P
  refine And.intro ?_ (fun i => ?_)
  · show (run (clampP P.length P) N (Cfg.mk 0 x)).pc = _
    rw [e, el]
    exact hr.1
  · show (run (clampP P.length P) N (Cfg.mk 0 x)).regs i = y i
    rw [e]
    exact hr.2 i

theorem clamp_inside (P : List Ins) (N : Nat) (x y : Nat -> List Bool)
    (hr : Runs P N 0 x P.length y) (hin : Inside P N (Cfg.mk 0 x)) :
    Inside (clampP P.length P) N (Cfg.mk 0 x) := by
  intro m hm
  have hpc := pc_le P N x y hr hin
  have e := run_clamp P.length P m (Cfg.mk 0 x)
    (fun k hk => hpc k (Nat.lt_trans hk hm))
  have ⟨ins, hi⟩ := hin m hm
  rw [e]
  exact Exists.intro (clampI P.length ins) (nthI_map_some _ P _ ins hi)

end Found.Pnp289

#print axioms Found.Pnp289.clampN_le
#print axioms Found.Pnp289.clampN_id
#print axioms Found.Pnp289.nthI_map_some
#print axioms Found.Pnp289.nthI_map_none
#print axioms Found.Pnp289.nthI_lt
#print axioms Found.Pnp289.tgt_clamp
#print axioms Found.Pnp289.step_clamp
#print axioms Found.Pnp289.run_clamp
#print axioms Found.Pnp289.len_map
#print axioms Found.Pnp289.pc_le
#print axioms Found.Pnp289.clamp_runs
#print axioms Found.Pnp289.clamp_inside
