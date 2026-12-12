/-
  T330 piece 670. found/Pnp670 -- the frame rule of a register machine (route (a)-2: a block of k
  steps can run on the top parts of the stacks alone).

  Fr k S c d says c is d with the bits S r put under every register r, the program counters agree,
  and each register of d has at least k bits or nothing is put under it. Then one step keeps the
  relation with k - 1 (step_fr), so k steps of c are k steps of d with the same bits under every
  register (run_frame). A block of k steps is thus computed from the program counter and the top
  k bits of each stack, and its effect is to replace those top bits; the PPST block graph is built
  from this.
    * Fr; upd_app, step_fr, run_fr, run_frame.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp668

namespace Found.Pnp670

open Found.Pnp20 (Ins Cfg selR upd nthI popTo exec step run)

/-- c is d with S r put under every register r; each register of d has k bits or S r is empty. -/
def Fr (k : Nat) (S : Nat -> List Bool) (c d : Cfg) : Prop :=
  c.pc = d.pc /\ forall r, c.regs r = d.regs r ++ S r /\ (k <= (d.regs r).length \/ S r = [])

theorem upd_app (k : Nat) (S : Nat -> List Bool) (x y : Nat -> List Bool)
    (h : forall i, x i = y i ++ S i /\ (k <= (y i).length \/ S i = [])) (r : Nat) (v w : List Bool)
    (hv : v = w ++ S r) (hl : k <= w.length \/ S r = []) :
    forall i, upd x r v i = upd y r w i ++ S i /\ (k <= (upd y r w i).length \/ S i = []) := by
  intro i
  show selR (Nat.beq i r) v (x i) = selR (Nat.beq i r) w (y i) ++ S i /\
    (k <= (selR (Nat.beq i r) w (y i)).length \/ S i = [])
  cases e : Nat.beq i r with
  | true =>
    rw [Found.Pnp668.beq_eq i r e]
    exact And.intro hv hl
  | false => exact h i

theorem weak (k : Nat) (S : Nat -> List Bool) (y : Nat -> List Bool) (x : Nat -> List Bool)
    (h : forall i, x i = y i ++ S i /\ (k + 1 <= (y i).length \/ S i = [])) :
    forall i, x i = y i ++ S i /\ (k <= (y i).length \/ S i = []) := fun i =>
  And.intro (h i).1 (match (h i).2 with
    | Or.inl q => Or.inl (Nat.le_of_succ_le q)
    | Or.inr q => Or.inr q)

theorem step_fr (p : List Ins) (k : Nat) (S : Nat -> List Bool) (c d : Cfg) (h : Fr (k + 1) S c d) :
    Fr k S (step p c) (step p d) := by
  obtain ⟨hpc, hr⟩ := h
  show Fr k S (exec c (nthI p c.pc)) (exec d (nthI p d.pc))
  rw [<- hpc]
  cases nthI p c.pc with
  | none => exact And.intro hpc (weak k S d.regs c.regs hr)
  | some ins =>
    cases ins with
    | jmp l => exact And.intro rfl (weak k S d.regs c.regs hr)
    | push r b =>
      refine And.intro (congrArg (fun q => q + 1) hpc) ?_
      refine upd_app k S c.regs d.regs (weak k S d.regs c.regs hr) r (b :: c.regs r) (b :: d.regs r) ?_ ?_
      · show b :: c.regs r = b :: (d.regs r ++ S r)
        rw [(hr r).1]
      · cases (hr r).2 with
        | inl q => exact Or.inl (Nat.le_trans (Nat.le_of_succ_le q) (Nat.le_succ _))
        | inr q => exact Or.inr q
    | pop r e z o =>
      show Fr k S (popTo c r e z o (c.regs r)) (popTo d r e z o (d.regs r))
      have hc := (hr r).1
      have hl := (hr r).2
      cases ed : d.regs r with
      | nil =>
        rw [ed] at hc hl
        cases hl with
        | inl q => exact absurd q (Nat.not_succ_le_zero k)
        | inr q =>
          rw [q] at hc
          rw [hc]
          exact And.intro rfl (weak k S d.regs c.regs hr)
      | cons a u =>
        rw [ed] at hc hl
        rw [hc]
        have hl' : k <= u.length \/ S r = [] := match hl with
          | Or.inl q => Or.inl (Nat.le_of_succ_le_succ q)
          | Or.inr q => Or.inr q
        cases a with
        | false =>
          exact And.intro rfl (upd_app k S c.regs d.regs (weak k S d.regs c.regs hr) r (u ++ S r) u rfl hl')
        | true =>
          exact And.intro rfl (upd_app k S c.regs d.regs (weak k S d.regs c.regs hr) r (u ++ S r) u rfl hl')

theorem run_fr (p : List Ins) (S : Nat -> List Bool) : forall (k : Nat) (c d : Cfg), Fr k S c d ->
    Fr 0 S (run p k c) (run p k d)
  | 0, _, _, h => h
  | k + 1, c, d, h => run_fr p S k (step p c) (step p d) (step_fr p k S c d h)

/-- k steps on stacks with bits put under them are k steps on the stacks alone. -/
theorem run_frame (p : List Ins) (S : Nat -> List Bool) (k : Nat) (c d : Cfg) (h : Fr k S c d) :
    (run p k c).pc = (run p k d).pc /\ forall r, (run p k c).regs r = (run p k d).regs r ++ S r :=
  have q := run_fr p S k c d h
  And.intro q.1 (fun r => (q.2 r).1)

end Found.Pnp670

#print axioms Found.Pnp670.upd_app
#print axioms Found.Pnp670.weak
#print axioms Found.Pnp670.step_fr
#print axioms Found.Pnp670.run_fr
#print axioms Found.Pnp670.run_frame
