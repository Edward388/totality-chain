/-
  T330 piece 668. found/Pnp668 -- k steps of a register machine see only the top k bits of every
  register (route (a)-2, PNP_MAP 2026-12-11 39: the register machine of Pnp20 is a machine of bit
  stacks, so the block argument of Paul, Pippenger, Szemeredi and Trotter applies to it).

  TopEq m u v says the stacks u and v agree on their top m bits (both shorter stacks must be
  equal). If two configurations have the same program counter and every register agrees on its
  top n + k bits, then after k steps they have the same program counter and every register agrees
  on its top n bits (run_top). In particular the control path of a block of k steps is decided by
  the top k bits of each register. This is the locality a stack has and a random-access register
  does not.
    * TopEq, TopAll; app_assoc', len_app, beq_eq (local list and number facts);
    * top_succ, top_refl, top_upd, step_top, run_top, run_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20

namespace Found.Pnp668

open Found.Pnp20 (Ins Cfg selR upd nthI popTo exec step run)

/-- The stacks agree on their top m bits. -/
def TopEq : Nat -> List Bool -> List Bool -> Prop
  | 0, _, _ => True
  | _ + 1, [], [] => True
  | _ + 1, [], _ :: _ => False
  | _ + 1, _ :: _, [] => False
  | m + 1, a :: u, b :: v => a = b /\ TopEq m u v

/-- Every register agrees on its top m bits. -/
def TopAll (m : Nat) (c d : Cfg) : Prop := forall r, TopEq m (c.regs r) (d.regs r)

theorem app_assoc' : forall (x y z : List Bool), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | b :: x, y, z => congrArg (b :: ·) (app_assoc' x y z)

theorem len_app {β : Type} : forall (A B : List β), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_assoc, Nat.add_comm B.length 1, <- Nat.add_assoc]

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem top_succ : forall (m : Nat) (u v : List Bool), TopEq (m + 1) u v -> TopEq m u v
  | 0, _, _, _ => True.intro
  | _ + 1, [], [], _ => True.intro
  | _ + 1, [], _ :: _, h => nomatch h
  | _ + 1, _ :: _, [], h => nomatch h
  | m + 1, _ :: u, _ :: v, h => And.intro h.1 (top_succ m u v h.2)

theorem top_refl : forall (m : Nat) (u : List Bool), TopEq m u u
  | 0, _ => True.intro
  | _ + 1, [] => True.intro
  | m + 1, _ :: u => And.intro rfl (top_refl m u)

theorem top_upd (m : Nat) (x y : Nat -> List Bool) (hx : forall i, TopEq m (x i) (y i)) (r : Nat)
    (v w : List Bool) (hv : TopEq m v w) : forall i, TopEq m (upd x r v i) (upd y r w i) := by
  intro i
  show TopEq m (selR (Nat.beq i r) v (x i)) (selR (Nat.beq i r) w (y i))
  cases Nat.beq i r with
  | true => exact hv
  | false => exact hx i

theorem step_top (p : List Ins) (n : Nat) (c d : Cfg) (hpc : c.pc = d.pc) (h : TopAll (n + 1) c d) :
    (step p c).pc = (step p d).pc /\ TopAll n (step p c) (step p d) := by
  show (exec c (nthI p c.pc)).pc = (exec d (nthI p d.pc)).pc /\
    TopAll n (exec c (nthI p c.pc)) (exec d (nthI p d.pc))
  rw [<- hpc]
  cases nthI p c.pc with
  | none => exact And.intro hpc (fun r => top_succ n _ _ (h r))
  | some ins =>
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

theorem e1 (n k : Nat) : n + (k + 1) = n + k + 1 := rfl

/-- k steps from configurations agreeing on the top n + k bits agree on the top n bits. -/
theorem run_top (p : List Ins) (n : Nat) : forall (k : Nat) (c d : Cfg), c.pc = d.pc -> TopAll (n + k) c d ->
    (run p k c).pc = (run p k d).pc /\ TopAll n (run p k c) (run p k d)
  | 0, _, _, hpc, h => And.intro hpc h
  | k + 1, c, d, hpc, h => by
    have h1 := step_top p (n + k) c d hpc h
    exact run_top p n k (step p c) (step p d) h1.1 h1.2

/-- The control path of k steps is decided by the top k bits of every register. -/
theorem run_pc (p : List Ins) (k : Nat) (c d : Cfg) (hpc : c.pc = d.pc) (h : TopAll k c d) :
    (run p k c).pc = (run p k d).pc :=
  (run_top p 0 k c d hpc (by rw [Nat.zero_add]; exact h)).1

end Found.Pnp668

#print axioms Found.Pnp668.app_assoc'
#print axioms Found.Pnp668.len_app
#print axioms Found.Pnp668.beq_eq
#print axioms Found.Pnp668.top_succ
#print axioms Found.Pnp668.top_refl
#print axioms Found.Pnp668.top_upd
#print axioms Found.Pnp668.step_top
#print axioms Found.Pnp668.e1
#print axioms Found.Pnp668.run_top
#print axioms Found.Pnp668.run_pc
