/-
  T330 piece 1904. found/Pnp1904 -- the window start and the short-read run keep pointwise equality
  (route (a)-2, PNP_MAP note 91 progress 571, completeness step H9d1e25-9x): two configurations with
  the same pc and pointwise equal registers (Eqv, Pnp20) stay so under a step of the short-read
  machine (exec_eqv for the base instructions, outW_eqv for the indexed read, istepW_eqv) and under any
  number of steps (irunW_eqv). The window start winCfg (Pnp746) of node w under two skeletons that are
  equal at every node u <= w is pointwise equal (winCfg_eqv: same pc, and each register is the stack
  of window reads, equal by rdC_congr, Pnp1903, with the same height). These are steps (b) and (c) of
  the route for the congruence of F2 in the skeleton (PNP_MAP progress 569).

  exec_eqv, outW_eqv, istepW_eqv, irunW_eqv, winCfg_eqv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1903
import found.Pnp1237
import found.Pnp746

namespace Found.Pnp1904

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg Eqv upd upd_eqv popTo exec)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1237 (outW iexecW istepW irunW)
open Found.Pnp746 (winCfg mkL_congr)

theorem exec_eqv (c d : Cfg) (h : Eqv c d) (o : Option Ins) : Eqv (exec c o) (exec d o) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      cases o with
      | none => exact h
      | some ins =>
        cases ins with
        | push r b =>
          refine And.intro rfl (fun i => ?_)
          show upd x r (b :: x r) i = upd y r (b :: y r) i
          have hxy : x r = y r := h.2 r
          rw [hxy]; exact upd_eqv x y h.2 r _ i
        | pop r e z o =>
          show Eqv (popTo (Cfg.mk pc x) r e z o (x r)) (popTo (Cfg.mk pc y) r e z o (y r))
          have hxy : x r = y r := h.2 r
          rw [hxy]
          cases y r with
          | nil => exact And.intro rfl h.2
          | cons b t =>
            cases b with
            | false => exact And.intro rfl (upd_eqv x y h.2 r t)
            | true => exact And.intro rfl (upd_eqv x y h.2 r t)
        | jmp l => exact And.intro rfl h.2

theorem outW_eqv (m : Nat) (xs : List (List Bool)) (x y : Nat -> List Bool) (h : forall i, x i = y i) (k i : Nat) :
    outW m xs x k i = outW m xs y k i := by
  unfold outW
  rw [h i]

theorem istepW_eqv (m : Nat) (xs : List (List Bool)) (p : List IIns) (c d : Cfg) (h : Eqv c d) :
    Eqv (istepW m xs p c) (istepW m xs p d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      show Eqv (iexecW m xs (Cfg.mk pc x) (inthI p pc)) (iexecW m xs (Cfg.mk pc y) (inthI p pc))
      cases inthI p pc with
      | none => exact h
      | some ins =>
        cases ins with
        | base ins => exact exec_eqv (Cfg.mk pc x) (Cfg.mk pc y) h (some ins)
        | rdx k i e z o =>
          show Eqv (match outW m xs x k i with
              | none => Cfg.mk e x
              | some false => Cfg.mk z x
              | some true => Cfg.mk o x)
            (match outW m xs y k i with
              | none => Cfg.mk e y
              | some false => Cfg.mk z y
              | some true => Cfg.mk o y)
          rw [outW_eqv m xs x y h.2 k i]
          cases outW m xs y k i with
          | none => exact And.intro rfl h.2
          | some bb =>
            cases bb with
            | false => exact And.intro rfl h.2
            | true => exact And.intro rfl h.2

theorem irunW_eqv (m : Nat) (xs : List (List Bool)) (p : List IIns) :
    forall n (c d : Cfg), Eqv c d -> Eqv (irunW m xs p n c) (irunW m xs p n d)
  | 0, _, _, h => h
  | n + 1, c, d, h => irunW_eqv m xs p n _ _ (istepW_eqv m xs p c d h)

theorem winCfg_eqv (c : Cfg) (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Found.Pnp743.Val) (w : Nat)
    (hH : forall u, u <= w -> H u = H' u) : Eqv (winCfg c b H vals w) (winCfg c b H' vals w) := by
  refine And.intro rfl (fun r => ?_)
  show Found.Pnp738.mkL (fun e => Found.Pnp743.rdC c b H vals w r ((Found.Pnp740.nthP (H w) r).1 + e)) (Found.Pnp740.nthP (H w) r).2 =
    Found.Pnp738.mkL (fun e => Found.Pnp743.rdC c b H' vals w r ((Found.Pnp740.nthP (H' w) r).1 + e)) (Found.Pnp740.nthP (H' w) r).2
  rw [hH w (Nat.le_refl w)]
  exact mkL_congr _ _ _ (fun e _ => Found.Pnp1903.rdC_congr c b H H' vals w r _ hH)

end Found.Pnp1904

#print axioms Found.Pnp1904.exec_eqv
#print axioms Found.Pnp1904.outW_eqv
#print axioms Found.Pnp1904.istepW_eqv
#print axioms Found.Pnp1904.irunW_eqv
#print axioms Found.Pnp1904.winCfg_eqv
