/-
  T330 piece 1256. found/Pnp1256 -- runs of the short-read machine that agree on the registers a
  program names (route (a)-2, step (viii): Pnp744 for the short-read machine of Pnp1237).

  ProgOK mw xw p k: every push and pop of p names a register below k, and every indexed read names
  an index register i with i < k. Then one short-read step and any number
  of steps keep EqvK k (step_eqvK, run_eqvK): same pc and the same registers below k.
    * ProgOK; outW_eqvK, step_eqvK, run_eqvK.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1255
import found.Pnp744

namespace Found.Pnp1256

open Found.Pnp20 (Ins Cfg upd popTo exec)
open Found.Pnp774 (IIns inthI)
open Found.Pnp744 (EqvK upd_eqvK)
open Found.Pnp1237 (outW iexecW istepW irunW)

/-- All registers named by the program, including its index registers, are below k. -/
def ProgOK (_mw : Nat) (_xw : List (List Bool)) (p : List IIns) (k : Nat) : Prop :=
  (forall pc rr b, inthI p pc = some (IIns.base (Ins.push rr b)) -> rr < k) /\
  (forall pc rr e z o, inthI p pc = some (IIns.base (Ins.pop rr e z o)) -> rr < k) /\
  (forall pc kk i e z o, inthI p pc = some (IIns.rdx kk i e z o) -> i < k)

theorem outW_eqvK (mw : Nat) (xw : List (List Bool)) (k : Nat) (x y : Nat -> List Bool)
    (h : forall i, i < k -> x i = y i) (kk i : Nat) (hi : i < k) :
    outW mw xw x kk i = outW mw xw y kk i := by
  unfold outW
  rw [h i hi]

theorem step_eqvK (mw : Nat) (xw : List (List Bool)) (p : List IIns) (k : Nat)
    (hok : ProgOK mw xw p k) (c d : Cfg) (h : EqvK k c d) :
    EqvK k (istepW mw xw p c) (istepW mw xw p d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      show EqvK k (iexecW mw xw (Cfg.mk pc x) (inthI p pc)) (iexecW mw xw (Cfg.mk pc y) (inthI p pc))
      cases hn : inthI p pc with
      | none => exact h
      | some ins =>
        cases ins with
        | base ins =>
          show EqvK k (exec (Cfg.mk pc x) (some ins)) (exec (Cfg.mk pc y) (some ins))
          cases ins with
          | push r b =>
            refine And.intro rfl (fun i hi => ?_)
            show upd x r (b :: x r) i = upd y r (b :: y r) i
            have hxy : x r = y r := h.2 r (hok.1 pc r b hn)
            rw [hxy]; exact upd_eqvK k x y h.2 r _ i hi
          | pop r e z o =>
            show EqvK k (popTo (Cfg.mk pc x) r e z o (x r)) (popTo (Cfg.mk pc y) r e z o (y r))
            have hxy : x r = y r := h.2 r (hok.2.1 pc r e z o hn)
            rw [hxy]
            cases y r with
            | nil => exact And.intro rfl h.2
            | cons b t =>
              cases b with
              | false => exact And.intro rfl (upd_eqvK k x y h.2 r t)
              | true => exact And.intro rfl (upd_eqvK k x y h.2 r t)
          | jmp l => exact And.intro rfl h.2
        | rdx kk i e z o =>
          show EqvK k (match outW mw xw x kk i with
              | none => Cfg.mk e x
              | some false => Cfg.mk z x
              | some true => Cfg.mk o x)
            (match outW mw xw y kk i with
              | none => Cfg.mk e y
              | some false => Cfg.mk z y
              | some true => Cfg.mk o y)
          have q := hok.2.2 pc kk i e z o hn
          rw [outW_eqvK mw xw k x y h.2 kk i q]
          cases outW mw xw y kk i with
          | none => exact And.intro rfl h.2
          | some bb =>
            cases bb with
            | false => exact And.intro rfl h.2
            | true => exact And.intro rfl h.2

theorem run_eqvK (mw : Nat) (xw : List (List Bool)) (p : List IIns) (k : Nat)
    (hok : ProgOK mw xw p k) : forall n (c d : Cfg), EqvK k c d ->
    EqvK k (irunW mw xw p n c) (irunW mw xw p n d)
  | 0, _, _, h => h
  | n + 1, c, d, h => run_eqvK mw xw p k hok n _ _ (step_eqvK mw xw p k hok c d h)

end Found.Pnp1256

#print axioms Found.Pnp1256.outW_eqvK
#print axioms Found.Pnp1256.step_eqvK
#print axioms Found.Pnp1256.run_eqvK
