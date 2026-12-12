/-
  T330 piece 410. found/Pnp410 -- the layout of the register program of a multi-tape machine and
  its halting exit (direction TM -> RM of P_RM = P_TM).

  The program prog M lays out the input loops of Pnp409 at addresses 0 and 6, then the one-step
  tree oneT of Pnp407 at rt M; its halting branch Hq M E q pushes the acceptance bit acc q on
  register 16 and jumps to E. The sizes of the trees do not depend on their jump targets
  (size_pushL, rd_size, one_size, l2_size), so the end address E0 M, the length of the program,
  can be used inside it (prog_len). Proved: the three pieces sit in prog M (sub_L1, sub_L2,
  sub_one); a halting run has a first halting time with the same configuration (first_halt); and
  from root, registers holding a halting stack configuration lead to E0 M in m + 2 steps with the
  acceptance bit on top of register 16 (exit_run).
    * Hq, rt, core, E0, prog;
    * size_pushL, rd_size, leaf_size, one_size, l2_size, prog_len, sub_self, sub_L1, sub_L2, sub_one,
      le_ex, first_halt, exit_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp409
import found.Owf4

namespace Found.Pnp410

open Found.Pnp20 (Ins Cfg upd upd_same)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp386 (MTM MC runM stepM step_halt run_halt)
open Found.Pnp401 (SC)
open Found.Pnp402 (PT size comp tgT rgT stT Sub len_app' comp_len sub_app tree_run)
open Found.Pnp403 (pushL rd)
open Found.Pnp407 (Enc oneT leafT one_halt)
open Found.Pnp409 (L1 L2 E2 B2)
open Found.Owf4 (outBit)

/-- The halting branch: push the acceptance bit on register 16 and jump to E. -/
def Hq (M : MTM) (E : Nat) (q : List Bool) : PT := .push 16 (M.acc q) (.jmpTo E)

theorem size_pushL (r : Nat) : forall (l : List Bool) (t : PT), size (pushL r l t) = size t + l.length
  | [], _ => rfl
  | b :: l, t => (size_pushL r l (.push r b t)).trans (Nat.add_right_comm (size t) 1 l.length)

theorem rd_size (r : Nat) (e : PT) : forall (k : Nat) (f g : List Bool -> PT),
    (forall l, size (f l) = size (g l)) -> size (rd r e k f) = size (rd r e k g)
  | 0, _, _, h => h []
  | k + 1, f, g, h => by
    have h1 := rd_size r e k (fun l => f (false :: l)) (fun l => g (false :: l)) (fun l => h _)
    have h2 := rd_size r e k (fun l => f (true :: l)) (fun l => g (true :: l)) (fun l => h _)
    show size e + size (rd r e k (fun l => f (false :: l))) + size (rd r e k (fun l => f (true :: l))) + 1 =
      size e + size (rd r e k (fun l => g (false :: l))) + size (rd r e k (fun l => g (true :: l))) + 1
    rw [h1, h2]

theorem leaf_size (M : MTM) (root E E' : Nat) (q : List Bool) :
    size (leafT M root (Hq M E) q) = size (leafT M root (Hq M E') q) := by
  show size (cond (M.halt q) (Hq M E q) _) = size (cond (M.halt q) (Hq M E' q) _)
  cases M.halt q with
  | true => rfl
  | false => rfl

/-- The size of the one-step tree does not depend on the exit address. -/
theorem one_size (M : MTM) (root E E' : Nat) : size (oneT M root (Hq M E)) = size (oneT M root (Hq M E')) :=
  rd_size 18 (.jmpTo root) M.m _ _ (fun q => leaf_size M root E E' q)

theorem l2_size (M : MTM) (a r r' : Nat) : size (L2 M a r) = size (L2 M a r') := by
  have hE : size (E2 M r) = size (E2 M r') :=
    (size_pushL 18 (Found.Pnp386.fixL M.m M.q0) (.jmpTo r)).trans
      (size_pushL 18 (Found.Pnp386.fixL M.m M.q0) (.jmpTo r')).symm
  exact congrArg (fun z => z + size (B2 M a false) + size (B2 M a true) + 1) hE

/-- The address of the one-step tree. -/
def rt (M : MTM) : Nat := 6 + size (L2 M 6 0)

def core (M : MTM) (E : Nat) : List Ins :=
  comp (L1 0 6) 0 ++ (comp (L2 M 6 (rt M)) 6 ++ comp (oneT M (rt M) (Hq M E)) (rt M))

/-- The end address. -/
def E0 (M : MTM) : Nat := rt M + size (oneT M (rt M) (Hq M 0))

def prog (M : MTM) : List Ins := core M (E0 M)

theorem prog_len (M : MTM) : (prog M).length = E0 M := by
  show (comp (L1 0 6) 0 ++ (comp (L2 M 6 (rt M)) 6 ++ comp (oneT M (rt M) (Hq M (E0 M))) (rt M))).length = E0 M
  rw [len_app', len_app', comp_len, comp_len, comp_len, l2_size M 6 (rt M) 0, one_size M (rt M) (E0 M) 0]
  exact (Nat.add_assoc 6 (size (L2 M 6 0)) (size (oneT M (rt M) (Hq M 0)))).symm

theorem sub_self (P : List Ins) : Sub P 0 P := by
  intro i ins h
  rw [Nat.zero_add]
  exact h

theorem sub_L1 (M : MTM) : Sub (prog M) 0 (comp (L1 0 6) 0) :=
  (sub_app (prog M) 0 _ _ (sub_self (prog M))).1

theorem sub_rest (M : MTM) :
    Sub (prog M) 6 (comp (L2 M 6 (rt M)) 6 ++ comp (oneT M (rt M) (Hq M (E0 M))) (rt M)) :=
  (sub_app (prog M) 0 _ _ (sub_self (prog M))).2

theorem sub_L2 (M : MTM) : Sub (prog M) 6 (comp (L2 M 6 (rt M)) 6) :=
  (sub_app (prog M) 6 _ _ (sub_rest M)).1

theorem sub_one (M : MTM) : Sub (prog M) (rt M) (comp (oneT M (rt M) (Hq M (E0 M))) (rt M)) := by
  have h := (sub_app (prog M) 6 _ _ (sub_rest M)).2
  have e : 6 + (comp (L2 M 6 (rt M)) 6).length = rt M := by
    rw [comp_len, l2_size M 6 (rt M) 0]
    rfl
  rw [e] at h
  exact h

theorem le_ex : forall (a b : Nat), a <= b -> Exists fun k : Nat => a + k = b
  | 0, b, _ => Exists.intro b (Nat.zero_add b)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h =>
    match le_ex a b (Nat.le_of_succ_le_succ h) with
    | Exists.intro k hk => Exists.intro k ((Nat.succ_add a k).trans (congrArg Nat.succ hk))

/-- A halting run has a first halting time, with the same configuration. -/
theorem first_halt (M : MTM) (c : MC) : forall N, M.halt (runM M N c).q = true ->
    Exists fun N0 => N0 <= N /\ M.halt (runM M N0 c).q = true /\
      (forall s, s < N0 -> M.halt (runM M s c).q = false) /\ runM M N c = runM M N0 c
  | 0, h => ⟨0, Nat.le_refl 0, h, fun s hs => absurd hs (Nat.not_lt_zero s), rfl⟩
  | N + 1, h => by
    cases e : M.halt (runM M N c).q with
    | true =>
      have ⟨N0, h1, h2, h3, h4⟩ := first_halt M c N e
      refine ⟨N0, Nat.le_succ_of_le h1, h2, h3, ?_⟩
      show stepM M (runM M N c) = runM M N0 c
      rw [h4]
      exact step_halt M _ h2
    | false =>
      refine ⟨N + 1, Nat.le_refl _, h, fun s hs => ?_, rfl⟩
      cases es : M.halt (runM M s c).q with
      | false => rfl
      | true =>
        have ⟨k, hk⟩ := le_ex s N (Nat.le_of_succ_le_succ hs)
        have hr := run_halt M c s es k
        rw [hk] at hr
        rw [hr, es] at e
        cases e

/-- From root, a halting stack configuration leads to the end address with the acceptance bit on
  top of register 16. -/
theorem exit_run (M : MTM) (P : List Ins) (root E : Nat) (hs : Sub P root (comp (oneT M root (Hq M E)) root))
    (sc : SC) (y : Nat -> List Bool) (he : Enc M sc y) (hh : M.halt sc.q = true) :
    Exists fun z => Runs P (2 + M.m) root y E z /\ Inside P (2 + M.m) (Cfg.mk root y) /\
      outBit (z 16) = M.acc sc.q := by
  have ⟨R, I⟩ := tree_run P (oneT M root (Hq M E)) root y hs
  have ⟨d1, d2, d3⟩ := one_halt M root (Hq M E) sc y he hh
  have R' : Runs P (stT (oneT M root (Hq M E)) y) root y E (rgT (Hq M E sc.q) (upd y 18 [])) :=
    ⟨R.1.trans d1, fun i => (R.2 i).trans (d2 i)⟩
  rw [d3] at R' I
  refine ⟨rgT (Hq M E sc.q) (upd y 18 []), R', I, ?_⟩
  show outBit (upd (upd y 18 []) 16 (M.acc sc.q :: upd y 18 [] 16) 16) = M.acc sc.q
  rw [upd_same]
  rfl

end Found.Pnp410

#print axioms Found.Pnp410.size_pushL
#print axioms Found.Pnp410.rd_size
#print axioms Found.Pnp410.leaf_size
#print axioms Found.Pnp410.one_size
#print axioms Found.Pnp410.l2_size
#print axioms Found.Pnp410.prog_len
#print axioms Found.Pnp410.sub_self
#print axioms Found.Pnp410.sub_L1
#print axioms Found.Pnp410.sub_rest
#print axioms Found.Pnp410.sub_L2
#print axioms Found.Pnp410.sub_one
#print axioms Found.Pnp410.le_ex
#print axioms Found.Pnp410.first_halt
#print axioms Found.Pnp410.exit_run
