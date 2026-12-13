/-
  T330 piece 1303. found/Pnp1303 -- blocks of an indexed machine with short index registers are
  local (route (a)-2, step (viii), PNP_MAP note 91 progress 41, route (1)): the window-read machine
  of Pnp1237 pays O(log n) steps per read, which breaks the o(n) budget of the checker. Instead ask
  that at every read the index register holds at most m bits (ShortOK). Two registers that agree
  on their top m + 1 bits, one of them at most m long, are equal (top_short), so the read gives the
  same answer on both, and k steps of the indexed machine itself (no shadows, no bound on the
  strings) from two configurations with the same program counter that agree on the top n + k bits
  of every register, n >= m, end with the same program counter and agree on the top n bits
  (irun_topS). This is Pnp1236.irun_top without shadow registers and without the 2^m bound.

  ShortOK; top_short, istep_topS, irun_topS.
    * ShortOK; top_short, istep_topS, irun_topS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1236

namespace Found.Pnp1303

open Found.Pnp20 (Ins Cfg selR upd popTo exec)
open Found.Pnp774 (binV bitAt strAt IIns inthI iexec istep irun)
open Found.Pnp668 (TopEq TopAll top_succ top_upd)
open Found.Pnp1236 (top_le exec_top)

/-- Every register read as an index by the instruction at the program counter has at most m bits. -/
def ShortOK (p : List IIns) (m : Nat) (c : Cfg) : Prop :=
  forall k i e z o, inthI p c.pc = some (.rdx k i e z o) -> (c.regs i).length <= m

theorem top_short : forall (m : Nat) (u v : List Bool), u.length <= m -> TopEq (m + 1) u v -> u = v
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => nomatch h
  | _, _ :: _, [], _, h => nomatch h
  | 0, _ :: _, _ :: _, hl, _ => nomatch hl
  | m + 1, a :: u, b :: v, hl, h => by
    have e1 : a = b := h.1
    rw [e1, top_short m u v (Nat.le_of_succ_le_succ hl) h.2]

/-- One step of the indexed machine with short index registers is local. -/
theorem istep_topS (xs : List (List Bool)) (p : List IIns) (m n : Nat) (hmn : m <= n)
    (c d : Cfg) (hc : ShortOK p m c) (hpc : c.pc = d.pc) (h : TopAll (n + 1) c d) :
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
      obtain ⟨q, eq⟩ := Found.Pnp1129.le_ex hmn
      have t1 : TopEq (m + 1) (c.regs i) (d.regs i) :=
        top_le _ _ (m + 1) q (by rw [Nat.add_right_comm, <- eq]; exact h i)
      have ro : strAt xs k (binV (c.regs i)) = strAt xs k (binV (d.regs i)) := by
        rw [top_short m (c.regs i) (d.regs i) s1 t1]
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

/-- k steps of the indexed machine with short index registers are local. -/
theorem irun_topS (xs : List (List Bool)) (p : List IIns) (m n : Nat) (hmn : m <= n) :
    forall (k : Nat) (c d : Cfg), (forall t, t < k -> ShortOK p m (irun xs p t c)) ->
    c.pc = d.pc -> TopAll (n + k) c d ->
    (irun xs p k c).pc = (irun xs p k d).pc /\ TopAll n (irun xs p k c) (irun xs p k d)
  | 0, _, _, _, hpc, h => And.intro hpc h
  | k + 1, c, d, hs, hpc, h => by
    have h1 := istep_topS xs p m (n + k) (Nat.le_trans hmn (Nat.le_add_right n k)) c d (hs 0 (Nat.succ_pos k)) hpc h
    exact irun_topS xs p m n hmn k (istep xs p c) (istep xs p d)
      (fun t ht => hs (t + 1) (Nat.succ_lt_succ ht)) h1.1 h1.2

end Found.Pnp1303

#print axioms Found.Pnp1303.top_short
#print axioms Found.Pnp1303.istep_topS
#print axioms Found.Pnp1303.irun_topS
