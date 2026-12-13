/-
  T330 piece 1236. found/Pnp1236 -- blocks of an indexed machine with shadows are local (route
  (a)-2, step (viii), PNP_MAP note 91 progress 27, route (4c): the indexed machine of Pnp774 reads
  a string at the binary value of a whole register, so the block locality of Pnp668 fails for it.
  Keep beside each index register i a shadow register sh i holding sor (Pnp1235) of it, and let all
  strings have at most 2^m bits. Then the outcome of a read depends only on the top m + 1 bits of
  the register and of its shadow (read_out), and k steps of the indexed machine from two
  configurations with the same program counter that agree on the top n + k bits of every register,
  n >= m, end with the same program counter and agree on the top n bits (irun_top), provided the
  shadows are kept at every read on the way (ShOK). This is Pnp668.run_top for the indexed machine).

  ShOK; tk_or, top_le, top_tk, str_window, read_out, exec_top, istep_top, irun_top.
    * ShOK; read_out, istep_top, irun_top.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1235
import found.Pnp668
import found.Pnp1129

namespace Found.Pnp1236

open Found.Pnp20 (Ins Cfg selR upd popTo exec)
open Found.Pnp774 (binV bitAt strAt IIns inthI iexec istep irun)
open Found.Pnp668 (TopEq TopAll top_succ top_upd)
open Found.Pnp1179 (pw)
open Found.Pnp1234 (anyT tk dp read_window)
open Found.Pnp1235 (hd sor flag_top)

/-- The shadow of every register read by the instruction at the program counter is kept. -/
def ShOK (p : List IIns) (sh : Nat -> Nat) (c : Cfg) : Prop :=
  forall k i e z o, inthI p c.pc = some (.rdx k i e z o) -> c.regs (sh i) = sor (c.regs i)

theorem tk_or : forall (m : Nat) (r : List Bool), (tk m r).length = m \/ anyT (dp m r) = false
  | 0, _ => Or.inl rfl
  | _ + 1, [] => Or.inr rfl
  | m + 1, _ :: r => match tk_or m r with
    | Or.inl h => Or.inl (congrArg Nat.succ h)
    | Or.inr h => Or.inr h

theorem top_le (u v : List Bool) (m : Nat) : forall c, TopEq (m + c) u v -> TopEq m u v
  | 0, h => h
  | c + 1, h => top_le u v m c (top_succ (m + c) u v h)

theorem top_tk : forall (m : Nat) (u v : List Bool), TopEq m u v -> tk m u = tk m v
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => nomatch h
  | _ + 1, _ :: _, [], h => nomatch h
  | m + 1, a :: u, b :: v, h => by
    show a :: tk m u = b :: tk m v
    rw [h.1, top_tk m u v h.2]

/-- A read of a string with at most 2^m bits. -/
theorem str_window (m : Nat) (r : List Bool) : forall (xs : List (List Bool)) (k : Nat),
    (forall x, x ∈ xs -> x.length <= pw 2 m) ->
    strAt xs k (binV r) = (match anyT (dp m r) with
      | true => none
      | false => strAt xs k (binV (tk m r)))
  | [], _, _ => by cases anyT (dp m r) <;> rfl
  | x :: _, 0, hx => by
    show bitAt x (binV r) = (match anyT (dp m r) with
      | true => none
      | false => bitAt x (binV (tk m r)))
    exact read_window x r m (hx x (List.Mem.head _)) (tk_or m r)
  | _ :: xs, k + 1, hx => str_window m r xs k (fun x h => hx x (List.Mem.tail _ h))

/-- The outcome of a read is decided by the top m + 1 bits of the register and its shadow. -/
theorem read_out (m : Nat) (xs : List (List Bool)) (hx : forall x, x ∈ xs -> x.length <= pw 2 m) (k : Nat)
    (r r' s s' : List Bool) (hs : s = sor r) (hs' : s' = sor r') (hr : TopEq (m + 1) r r')
    (hsh : TopEq (m + 1) s s') : strAt xs k (binV r) = strAt xs k (binV r') := by
  rw [str_window m r xs k hx, str_window m r' xs k hx, flag_top m r, flag_top m r', <- hs, <- hs',
    top_tk (m + 1) s s' hsh, top_tk m r r' (top_succ m r r' hr)]

theorem exec_top (n : Nat) (c d : Cfg) (hpc : c.pc = d.pc) (h : TopAll (n + 1) c d) (ins : Ins) :
    (exec c (some ins)).pc = (exec d (some ins)).pc /\ TopAll n (exec c (some ins)) (exec d (some ins)) := by
  cases ins with
  | push r b =>
    refine And.intro (congrArg (fun q => q + 1) hpc) ?_
    have hb : TopEq (n + 1 + 1) (b :: c.regs r) (b :: d.regs r) := And.intro rfl (h r)
    exact top_upd n c.regs d.regs (fun i => top_succ n _ _ (h i)) r (b :: c.regs r) (b :: d.regs r)
      (top_succ n _ _ (top_succ (n + 1) _ _ hb))
  | jmp l => exact And.intro rfl (fun r => top_succ n _ _ (h r))
  | pop r e z o =>
    show (popTo c r e z o (c.regs r)).pc = (popTo d r e z o (d.regs r)).pc /\
      TopAll n (popTo c r e z o (c.regs r)) (popTo d r e z o (d.regs r))
    have hr := h r
    cases ec : c.regs r with
    | nil =>
      cases ed : d.regs r with
      | nil => exact And.intro rfl (fun i => top_succ n _ _ (h i))
      | cons b v => rw [ec, ed] at hr; exact nomatch hr
    | cons a u =>
      cases ed : d.regs r with
      | nil => rw [ec, ed] at hr; exact nomatch hr
      | cons b v =>
        rw [ec, ed] at hr
        have hab : a = b := hr.1
        rw [<- hab]
        cases a with
        | false => exact And.intro rfl (top_upd n c.regs d.regs (fun i => top_succ n _ _ (h i)) r u v hr.2)
        | true => exact And.intro rfl (top_upd n c.regs d.regs (fun i => top_succ n _ _ (h i)) r u v hr.2)

/-- One step of the indexed machine with shadows is local. -/
theorem istep_top (xs : List (List Bool)) (p : List IIns) (sh : Nat -> Nat) (m n : Nat) (hmn : m <= n)
    (hx : forall x, x ∈ xs -> x.length <= pw 2 m) (c d : Cfg) (hc : ShOK p sh c) (hd' : ShOK p sh d)
    (hpc : c.pc = d.pc) (h : TopAll (n + 1) c d) :
    (istep xs p c).pc = (istep xs p d).pc /\ TopAll n (istep xs p c) (istep xs p d) := by
  show (iexec xs c (inthI p c.pc)).pc = (iexec xs d (inthI p d.pc)).pc /\
    TopAll n (iexec xs c (inthI p c.pc)) (iexec xs d (inthI p d.pc))
  rw [<- hpc]
  cases ei : inthI p c.pc with
  | none => exact And.intro hpc (fun r => top_succ n _ _ (h r))
  | some ins =>
    cases ins with
    | base ins => exact exec_top n c d hpc h ins
    | rdx k i e z o =>
      have s1 := hc k i e z o ei
      have s2 := hd' k i e z o (by rw [<- hpc]; exact ei)
      obtain ⟨q, eq⟩ := Found.Pnp1129.le_ex hmn
      have t1 : TopEq (m + 1) (c.regs i) (d.regs i) :=
        top_le _ _ (m + 1) q (by rw [Nat.add_right_comm, <- eq]; exact h i)
      have t2 : TopEq (m + 1) (c.regs (sh i)) (d.regs (sh i)) :=
        top_le _ _ (m + 1) q (by rw [Nat.add_right_comm, <- eq]; exact h (sh i))
      have ro := read_out m xs hx k (c.regs i) (d.regs i) (c.regs (sh i)) (d.regs (sh i)) s1 s2 t1 t2
      show (match strAt xs k (binV (c.regs i)) with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs).pc =
        (match strAt xs k (binV (d.regs i)) with
          | none => Cfg.mk e d.regs
          | some false => Cfg.mk z d.regs
          | some true => Cfg.mk o d.regs).pc /\
        TopAll n (match strAt xs k (binV (c.regs i)) with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs)
        (match strAt xs k (binV (d.regs i)) with
          | none => Cfg.mk e d.regs
          | some false => Cfg.mk z d.regs
          | some true => Cfg.mk o d.regs)
      rw [ro]
      cases strAt xs k (binV (d.regs i)) with
      | none => exact And.intro rfl (fun r => top_succ n _ _ (h r))
      | some b =>
        cases b with
        | false => exact And.intro rfl (fun r => top_succ n _ _ (h r))
        | true => exact And.intro rfl (fun r => top_succ n _ _ (h r))

/-- k steps of the indexed machine with shadows are local. -/
theorem irun_top (xs : List (List Bool)) (p : List IIns) (sh : Nat -> Nat) (m n : Nat) (hmn : m <= n)
    (hx : forall x, x ∈ xs -> x.length <= pw 2 m) : forall (k : Nat) (c d : Cfg),
    (forall t, t < k -> ShOK p sh (irun xs p t c) /\ ShOK p sh (irun xs p t d)) ->
    c.pc = d.pc -> TopAll (n + k) c d ->
    (irun xs p k c).pc = (irun xs p k d).pc /\ TopAll n (irun xs p k c) (irun xs p k d)
  | 0, _, _, _, hpc, h => And.intro hpc h
  | k + 1, c, d, hs, hpc, h => by
    have h0 := hs 0 (Nat.succ_pos k)
    have h1 := istep_top xs p sh m (n + k) (Nat.le_trans hmn (Nat.le_add_right n k)) hx c d h0.1 h0.2 hpc h
    exact irun_top xs p sh m n hmn hx k (istep xs p c) (istep xs p d)
      (fun t ht => hs (t + 1) (Nat.succ_lt_succ ht)) h1.1 h1.2

end Found.Pnp1236

#print axioms Found.Pnp1236.tk_or
#print axioms Found.Pnp1236.top_le
#print axioms Found.Pnp1236.top_tk
#print axioms Found.Pnp1236.str_window
#print axioms Found.Pnp1236.read_out
#print axioms Found.Pnp1236.exec_top
#print axioms Found.Pnp1236.istep_top
#print axioms Found.Pnp1236.irun_top
