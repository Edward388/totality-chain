/-
  T330 piece 744. found/Pnp744 -- runs that agree on the registers a program names (route (a)-2,
  step (iv): the local rule rebuilds only the registers r < k).

  EqvK k c d: same pc and the same registers r < k. If every push and pop of p names a register
  below k (Pnp57.ProgOK p k), one step and then any number of steps keep EqvK (step_eqvK,
  run_eqvK): a run is determined by the pc and the registers below k, so the block map can be fed
  the rebuilt windows of those registers only.
    * EqvK; upd_eqvK, step_eqvK, run_eqvK.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp57

namespace Found.Pnp744

open Found.Pnp20 (Ins Cfg upd nthI popTo exec step run selR)
open Found.Pnp57 (ProgOK)

def EqvK (k : Nat) (c d : Cfg) : Prop := c.pc = d.pc /\ forall i, i < k -> c.regs i = d.regs i

theorem upd_eqvK (k : Nat) (x y : Nat -> List Bool) (h : forall i, i < k -> x i = y i) (r : Nat) (v : List Bool) :
    forall i, i < k -> upd x r v i = upd y r v i := by
  intro i hi
  show selR (Nat.beq i r) v (x i) = selR (Nat.beq i r) v (y i)
  rw [h i hi]

theorem step_eqvK (p : List Ins) (k : Nat) (hok : ProgOK p k) (c d : Cfg) (h : EqvK k c d) :
    EqvK k (step p c) (step p d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      show EqvK k (exec (Cfg.mk pc x) (nthI p pc)) (exec (Cfg.mk pc y) (nthI p pc))
      cases hn : nthI p pc with
      | none => exact h
      | some ins =>
        cases ins with
        | push r b =>
          refine And.intro rfl (fun i hi => ?_)
          show upd x r (b :: x r) i = upd y r (b :: y r) i
          have hxy : x r = y r := h.2 r (hok.1 pc r b hn)
          rw [hxy]; exact upd_eqvK k x y h.2 r _ i hi
        | pop r e z o =>
          show EqvK k (popTo (Cfg.mk pc x) r e z o (x r)) (popTo (Cfg.mk pc y) r e z o (y r))
          have hxy : x r = y r := h.2 r (hok.2 pc r e z o hn)
          rw [hxy]
          cases y r with
          | nil => exact And.intro rfl h.2
          | cons b t =>
            cases b with
            | false => exact And.intro rfl (upd_eqvK k x y h.2 r t)
            | true => exact And.intro rfl (upd_eqvK k x y h.2 r t)
        | jmp l => exact And.intro rfl h.2

theorem run_eqvK (p : List Ins) (k : Nat) (hok : ProgOK p k) : forall n (c d : Cfg), EqvK k c d ->
    EqvK k (run p n c) (run p n d)
  | 0, _, _, h => h
  | n + 1, c, d, h => run_eqvK p k hok n _ _ (step_eqvK p k hok c d h)

end Found.Pnp744

#print axioms Found.Pnp744.upd_eqvK
#print axioms Found.Pnp744.step_eqvK
#print axioms Found.Pnp744.run_eqvK
