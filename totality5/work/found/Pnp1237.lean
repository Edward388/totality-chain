/-
  T330 piece 1237. found/Pnp1237 -- the short-read machine and its frame rule (route (a)-2, step
  (viii), PNP_MAP note 91 progress 41, route (1)): the short-read machine answers an indexed read
  natively when the index register has at most m bits and takes the empty branch otherwise (outW),
  so it never looks below the top m + 1 cells of a register. While every index register read on
  the way has at most m bits (Pnp1303.ShortOK) it runs exactly as the indexed machine (istep_eqW,
  irun_eqW), and it has the frame rule of Pnp670: k steps on stacks with bits put under every
  register are k steps on the stacks alone, as long as each register keeps m + 1 bits above the
  bits put under it (run_frameW). A checker can follow the test 'at most m bits' in O(1) steps per
  step with two unary counters per register, which a test on the m-th cell cannot.

  dp_short, dp_long, outW, iexecW, istepW, irunW; out_eq, istep_eqW, irun_eqW, app_nil', tk_app,
  tk_fr, len_le_app, outW_fr, step_frW, run_frW, run_frameW.
    * outW, irunW; irun_eqW, run_frameW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1303
import found.Pnp670

namespace Found.Pnp1237

open Found.Pnp20 (Ins Cfg selR upd popTo exec)
open Found.Pnp774 (binV strAt IIns inthI iexec istep irun)
open Found.Pnp670 (Fr upd_app weak)
open Found.Pnp1234 (tk dp)
open Found.Pnp1303 (ShortOK)

theorem dp_short : forall (m : Nat) (l : List Bool), l.length <= m -> dp m l = []
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], _ => rfl
  | m + 1, _ :: l, h => dp_short m l (Nat.le_of_succ_le_succ h)

theorem dp_long : forall (m : Nat) (l : List Bool), m + 1 <= l.length ->
    Exists fun a : Bool => Exists fun t : List Bool => dp m l = a :: t
  | _, [], h => nomatch h
  | 0, a :: t, _ => ⟨a, t, rfl⟩
  | m + 1, _ :: l, h => dp_long m l (Nat.le_of_succ_le_succ h)

/-- The outcome of a short read: native when the index register has at most m bits. -/
def outW (m : Nat) (xs : List (List Bool)) (regs : Nat -> List Bool) (k i : Nat) : Option Bool :=
  match dp m (regs i) with
  | [] => strAt xs k (binV (regs i))
  | _ :: _ => none

def iexecW (m : Nat) (xs : List (List Bool)) (c : Cfg) : Option IIns -> Cfg
  | none => c
  | some (.base ins) => exec c (some ins)
  | some (.rdx k i e z o) => match outW m xs c.regs k i with
    | none => Cfg.mk e c.regs
    | some false => Cfg.mk z c.regs
    | some true => Cfg.mk o c.regs

def istepW (m : Nat) (xs : List (List Bool)) (p : List IIns) (c : Cfg) : Cfg :=
  iexecW m xs c (inthI p c.pc)

def irunW (m : Nat) (xs : List (List Bool)) (p : List IIns) : Nat -> Cfg -> Cfg
  | 0, c => c
  | n + 1, c => irunW m xs p n (istepW m xs p c)

theorem out_eq (m : Nat) (xs : List (List Bool)) (regs : Nat -> List Bool) (k i : Nat)
    (hs : (regs i).length <= m) : strAt xs k (binV (regs i)) = outW m xs regs k i := by
  show strAt xs k (binV (regs i)) = (match dp m (regs i) with
    | [] => strAt xs k (binV (regs i))
    | _ :: _ => none)
  rw [dp_short m (regs i) hs]

theorem istep_eqW (m : Nat) (xs : List (List Bool)) (p : List IIns) (c : Cfg) (hc : ShortOK p m c) :
    istep xs p c = istepW m xs p c := by
  show iexec xs c (inthI p c.pc) = iexecW m xs c (inthI p c.pc)
  cases ei : inthI p c.pc with
  | none => rfl
  | some ins =>
    cases ins with
    | base ins => rfl
    | rdx k i e z o =>
      show (match strAt xs k (binV (c.regs i)) with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs) =
        (match outW m xs c.regs k i with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs)
      rw [out_eq m xs c.regs k i (hc k i e z o ei)]

/-- The short-read machine runs as the indexed machine while index registers stay short. -/
theorem irun_eqW (m : Nat) (xs : List (List Bool)) (p : List IIns) : forall (k : Nat) (c : Cfg),
    (forall t, t < k -> ShortOK p m (irun xs p t c)) -> irun xs p k c = irunW m xs p k c
  | 0, _, _ => rfl
  | k + 1, c, h => by
    show irun xs p k (istep xs p c) = irunW m xs p k (istepW m xs p c)
    rw [<- istep_eqW m xs p c (h 0 (Nat.succ_pos k))]
    exact irun_eqW m xs p k (istep xs p c) (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil' l)

theorem tk_app : forall (k : Nat) (w s : List Bool), k <= w.length -> tk k (w ++ s) = tk k w
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, b :: w, s, h => congrArg (List.cons b) (tk_app k w s (Nat.le_of_succ_le_succ h))

theorem tk_fr (k : Nat) (w s : List Bool) (h : k <= w.length \/ s = []) : tk k (w ++ s) = tk k w := by
  cases h with
  | inl q => exact tk_app k w s q
  | inr q => rw [q, app_nil']

theorem len_le_app : forall (u v : List Bool), u.length <= (u ++ v).length
  | [], _ => Nat.zero_le _
  | _ :: u, v => Nat.succ_le_succ (len_le_app u v)

theorem outW_fr (m n : Nat) (hm : m + 1 <= n) (S : Nat -> List Bool) (xs : List (List Bool))
    (x y : Nat -> List Bool) (h : forall i, x i = y i ++ S i /\ (n <= (y i).length \/ S i = [])) (k i : Nat) :
    outW m xs x k i = outW m xs y k i := by
  show (match dp m (x i) with
    | [] => strAt xs k (binV (x i))
    | _ :: _ => none) =
    (match dp m (y i) with
    | [] => strAt xs k (binV (y i))
    | _ :: _ => none)
  cases (h i).2 with
  | inr q => rw [(h i).1, q, app_nil']
  | inl q =>
    have q1 : m + 1 <= (y i).length := Nat.le_trans hm q
    have q2 : m + 1 <= (x i).length := by
      rw [(h i).1]; exact Nat.le_trans q1 (len_le_app (y i) (S i))
    obtain ⟨a1, t1, e1⟩ := dp_long m (x i) q2
    obtain ⟨a2, t2, e2⟩ := dp_long m (y i) q1
    rw [e1, e2]

theorem step_frW (m : Nat) (xs : List (List Bool)) (p : List IIns) (k : Nat) (hm : m <= k)
    (S : Nat -> List Bool) (c d : Cfg) (h : Fr (k + 1) S c d) :
    Fr k S (istepW m xs p c) (istepW m xs p d) := by
  obtain ⟨hpc, hr⟩ := h
  show Fr k S (iexecW m xs c (inthI p c.pc)) (iexecW m xs d (inthI p d.pc))
  rw [<- hpc]
  cases inthI p c.pc with
  | none => exact And.intro hpc (weak k S d.regs c.regs hr)
  | some ins =>
    cases ins with
    | base ins =>
      exact Found.Pnp670.step_fr [ins] k S (Cfg.mk 0 c.regs) (Cfg.mk 0 d.regs) (And.intro rfl hr) |> fun q => by
        cases ins with
        | jmp l => exact And.intro rfl (weak k S d.regs c.regs hr)
        | push r b => exact And.intro (congrArg (fun q => q + 1) hpc) q.2
        | pop r e z o =>
          refine And.intro ?_ q.2
          show (popTo c r e z o (c.regs r)).pc = (popTo d r e z o (d.regs r)).pc
          have q1 := q.1
          exact q1
    | rdx kk i e z o =>
      show Fr k S (match outW m xs c.regs kk i with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs)
        (match outW m xs d.regs kk i with
          | none => Cfg.mk e d.regs
          | some false => Cfg.mk z d.regs
          | some true => Cfg.mk o d.regs)
      rw [outW_fr m (k + 1) (Nat.succ_le_succ hm) S xs c.regs d.regs hr kk i]
      cases outW m xs d.regs kk i with
      | none => exact And.intro rfl (weak k S d.regs c.regs hr)
      | some b =>
        cases b with
        | false => exact And.intro rfl (weak k S d.regs c.regs hr)
        | true => exact And.intro rfl (weak k S d.regs c.regs hr)

theorem run_frW (m : Nat) (xs : List (List Bool)) (p : List IIns) (S : Nat -> List Bool)
    (n : Nat) (hm : m <= n) : forall (k : Nat) (c d : Cfg), Fr (n + k) S c d ->
    Fr n S (irunW m xs p k c) (irunW m xs p k d)
  | 0, _, _, h => h
  | k + 1, c, d, h => run_frW m xs p S n hm k (istepW m xs p c) (istepW m xs p d)
      (step_frW m xs p (n + k) (Nat.le_trans hm (Nat.le_add_right n k)) S c d h)

/-- k window-read steps on stacks with bits put under them are k steps on the stacks alone. -/
theorem run_frameW (m : Nat) (xs : List (List Bool)) (p : List IIns) (S : Nat -> List Bool)
    (n k : Nat) (hm : m <= n) (c d : Cfg) (h : Fr (n + k) S c d) :
    (irunW m xs p k c).pc = (irunW m xs p k d).pc /\
      forall r, (irunW m xs p k c).regs r = (irunW m xs p k d).regs r ++ S r :=
  have q := run_frW m xs p S n hm k c d h
  And.intro q.1 (fun r => (q.2 r).1)

end Found.Pnp1237

#print axioms Found.Pnp1237.dp_short
#print axioms Found.Pnp1237.dp_long
#print axioms Found.Pnp1237.out_eq
#print axioms Found.Pnp1237.istep_eqW
#print axioms Found.Pnp1237.irun_eqW
#print axioms Found.Pnp1237.app_nil'
#print axioms Found.Pnp1237.tk_app
#print axioms Found.Pnp1237.tk_fr
#print axioms Found.Pnp1237.len_le_app
#print axioms Found.Pnp1237.outW_fr
#print axioms Found.Pnp1237.step_frW
#print axioms Found.Pnp1237.run_frW
#print axioms Found.Pnp1237.run_frameW
