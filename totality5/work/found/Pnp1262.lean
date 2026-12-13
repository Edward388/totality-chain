/-
  T330 piece 1262. found/Pnp1262 -- short-read runs from pointwise equal configurations (route
  (a)-2, step (viii): Pnp20 step_eqv and run_eqv for the short-read machine of Pnp1237: if two
  configurations have the same pc and pointwise equal registers, so do their short-read runs).
    * step_eqv, run_eqv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1261

namespace Found.Pnp1262

open Found.Pnp20 (Ins Cfg upd popTo exec Eqv upd_eqv)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1237 (outW iexecW istepW irunW)

theorem step_eqv (mw : Nat) (xw : List (List Bool)) (p : List IIns) (c d : Cfg) (h : Eqv c d) :
    Eqv (istepW mw xw p c) (istepW mw xw p d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      show Eqv (iexecW mw xw (Cfg.mk pc x) (inthI p pc)) (iexecW mw xw (Cfg.mk pc y) (inthI p pc))
      cases inthI p pc with
      | none => exact h
      | some ins =>
        cases ins with
        | base ins =>
          show Eqv (exec (Cfg.mk pc x) (some ins)) (exec (Cfg.mk pc y) (some ins))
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
        | rdx kk i e z o =>
          show Eqv (match outW mw xw x kk i with
              | none => Cfg.mk e x
              | some false => Cfg.mk z x
              | some true => Cfg.mk o x)
            (match outW mw xw y kk i with
              | none => Cfg.mk e y
              | some false => Cfg.mk z y
              | some true => Cfg.mk o y)
          have q : outW mw xw x kk i = outW mw xw y kk i := by
            have hx : forall j, x j = y j := h.2
            unfold outW; rw [hx i]
          rw [q]
          cases outW mw xw y kk i with
          | none => exact And.intro rfl h.2
          | some bb =>
            cases bb with
            | false => exact And.intro rfl h.2
            | true => exact And.intro rfl h.2

theorem run_eqv (mw : Nat) (xw : List (List Bool)) (p : List IIns) :
    forall n (c d : Cfg), Eqv c d -> Eqv (irunW mw xw p n c) (irunW mw xw p n d)
  | 0, _, _, h => h
  | n + 1, c, d, h => run_eqv mw xw p n _ _ (step_eqv mw xw p c d h)

end Found.Pnp1262

#print axioms Found.Pnp1262.step_eqv
#print axioms Found.Pnp1262.run_eqv
