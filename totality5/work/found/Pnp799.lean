/-
  T330 piece 799. found/Pnp799 -- fragment runs of indexed programs (route (a)-2, route R1: the
  Runs calculus of Pnp21 for indexed programs).

  Indexed steps depend on the registers only pointwise (istep_eqv, irun_eqv). IRuns q n o x o' y
  says n steps from pc o with registers x reach pc o' with registers y; runs compose (iruns_seq).
  One read step goes to the target chosen by the bit read (irun1_rdx). A plain run of baseOf q
  that stays on plain instructions is an indexed run (iruns_of_base, through Pnp798).
    * istep_eqv, irun_eqv, IRuns, irun_add', iruns_seq, irun1_rdx, iruns_of_base.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp798
import found.Pnp21

namespace Found.Pnp799

open Found.Pnp20 (Ins Cfg Eqv exec popTo upd upd_eqv run)
open Found.Pnp21 (Runs)
open Found.Pnp774 (binV strAt IIns inthI iexec istep irun)
open Found.Pnp798 (baseOf OnBase irun_baseOf)

theorem istep_eqv (xs : List (List Bool)) (q : List IIns) (c d : Cfg) (h : Eqv c d) :
    Eqv (istep xs q c) (istep xs q d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.1
      subst e
      show Eqv (iexec xs (Cfg.mk pc x) (inthI q pc)) (iexec xs (Cfg.mk pc y) (inthI q pc))
      cases inthI q pc with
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
        | rdx k i e z o =>
          show Eqv (match strAt xs k (binV (x i)) with
            | none => Cfg.mk e x
            | some false => Cfg.mk z x
            | some true => Cfg.mk o x) (match strAt xs k (binV (y i)) with
            | none => Cfg.mk e y
            | some false => Cfg.mk z y
            | some true => Cfg.mk o y)
          have hxy : x i = y i := h.2 i
          rw [hxy]
          cases strAt xs k (binV (y i)) with
          | none => exact And.intro rfl h.2
          | some b => cases b with
            | false => exact And.intro rfl h.2
            | true => exact And.intro rfl h.2

theorem irun_eqv (xs : List (List Bool)) (q : List IIns) : forall n (c d : Cfg), Eqv c d ->
    Eqv (irun xs q n c) (irun xs q n d)
  | 0, _, _, h => h
  | n + 1, c, d, h => irun_eqv xs q n _ _ (istep_eqv xs q c d h)

def IRuns (xs : List (List Bool)) (q : List IIns) (n o : Nat) (x : Nat -> List Bool) (o' : Nat)
    (y : Nat -> List Bool) : Prop :=
  (irun xs q n (Cfg.mk o x)).pc = o' /\ forall i, (irun xs q n (Cfg.mk o x)).regs i = y i

theorem irun_add' (xs : List (List Bool)) (q : List IIns) : forall (m n : Nat) (c : Cfg),
    irun xs q (m + n) c = irun xs q n (irun xs q m c)
  | 0, n, c => by rw [Nat.zero_add]; rfl
  | m + 1, n, c => by
    rw [Nat.add_right_comm m 1 n]
    exact irun_add' xs q m n (istep xs q c)

theorem iruns_seq (xs : List (List Bool)) (q : List IIns) (n1 n2 o1 o2 o3 : Nat) (x y z : Nat -> List Bool)
    (h1 : IRuns xs q n1 o1 x o2 y) (h2 : IRuns xs q n2 o2 y o3 z) : IRuns xs q (n1 + n2) o1 x o3 z := by
  have e : Eqv (irun xs q n1 (Cfg.mk o1 x)) (Cfg.mk o2 y) := And.intro h1.1 h1.2
  have e2 := irun_eqv xs q n2 _ _ e
  show (irun xs q (n1 + n2) (Cfg.mk o1 x)).pc = o3 /\ forall i, (irun xs q (n1 + n2) (Cfg.mk o1 x)).regs i = z i
  rw [irun_add']
  exact And.intro (e2.1.trans h2.1) (fun i => (e2.2 i).trans (h2.2 i))

def bsel3 (v : Option Bool) (e z o : Nat) : Nat :=
  match v with
  | none => e
  | some false => z
  | some true => o

theorem irun1_rdx (xs : List (List Bool)) (q : List IIns) (o0 k i e z o : Nat)
    (h : inthI q o0 = some (.rdx k i e z o)) (x : Nat -> List Bool) :
    IRuns xs q 1 o0 x (bsel3 (strAt xs k (binV (x i))) e z o) x := by
  show (iexec xs (Cfg.mk o0 x) (inthI q o0)).pc = _ /\ forall j, (iexec xs (Cfg.mk o0 x) (inthI q o0)).regs j = x j
  rw [h]
  show (match strAt xs k (binV (x i)) with
    | none => Cfg.mk e x
    | some false => Cfg.mk z x
    | some true => Cfg.mk o x).pc = bsel3 (strAt xs k (binV (x i))) e z o /\ forall j, (match strAt xs k (binV (x i)) with
    | none => Cfg.mk e x
    | some false => Cfg.mk z x
    | some true => Cfg.mk o x).regs j = x j
  cases strAt xs k (binV (x i)) with
  | none => exact And.intro rfl (fun _ => rfl)
  | some b => cases b with
    | false => exact And.intro rfl (fun _ => rfl)
    | true => exact And.intro rfl (fun _ => rfl)

/-- A plain run of baseOf q on plain instructions is an indexed run. -/
theorem iruns_of_base (xs : List (List Bool)) (q : List IIns) (n o o' : Nat) (x y : Nat -> List Bool)
    (hb : OnBase q n (Cfg.mk o x)) (h : Runs (baseOf q) n o x o' y) : IRuns xs q n o x o' y := by
  show (irun xs q n (Cfg.mk o x)).pc = o' /\ forall i, (irun xs q n (Cfg.mk o x)).regs i = y i
  rw [irun_baseOf xs q n _ hb]
  exact h

end Found.Pnp799

#print axioms Found.Pnp799.istep_eqv
#print axioms Found.Pnp799.irun_eqv
#print axioms Found.Pnp799.irun_add'
#print axioms Found.Pnp799.iruns_seq
#print axioms Found.Pnp799.irun1_rdx
#print axioms Found.Pnp799.iruns_of_base
