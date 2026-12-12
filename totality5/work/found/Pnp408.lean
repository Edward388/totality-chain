/-
  T330 piece 408. found/Pnp408 -- looping a program tree, and running a multi-tape machine for
  N steps on the register machine (direction TM -> RM of P_RM = P_TM).

  A program tree T laid out at address a whose run from every x satisfying I (k + 1) jumps back to
  a with registers satisfying I k, in at most B steps, can be iterated: from I k it reaches a again
  with I 0 in at most B * k steps, staying on the program (loop_run). With T the one-step tree of a
  machine (Pnp407) this runs N non-halting steps of the stack machine (mach_run): the registers end
  holding runS M N sc, every register other than 18 and the stack registers of tapes 0 .. nt is
  unchanged, in at most B * N steps.
    * Oth, Inv, Bd;
    * split_lt, inside_seq, loop_run, mach_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp407

namespace Found.Pnp408

open Found.Pnp20 (Ins Cfg run run_add run_eqv)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp68 (Inside)
open Found.Pnp386 (MTM)
open Found.Pnp401 (SC stepS runS)
open Found.Pnp402 (PT comp tgT rgT stT Sub tree_run)
open Found.Pnp405 (rL rR)
open Found.Pnp407 (Enc oneT one_step)

theorem split_lt (n2 : Nat) : forall n1 m : Nat, m < n1 + n2 ->
    Or (m < n1) (Exists fun m' => m = n1 + m' /\ m' < n2)
  | 0, m, h => by
    rw [Nat.zero_add] at h
    exact Or.inr ⟨m, (Nat.zero_add m).symm, h⟩
  | _ + 1, 0, _ => Or.inl (Nat.zero_lt_succ _)
  | n1 + 1, m + 1, h => by
    rw [Nat.succ_add] at h
    cases split_lt n2 n1 m (Nat.lt_of_succ_lt_succ h) with
    | inl h' => exact Or.inl (Nat.succ_lt_succ h')
    | inr h' =>
      have ⟨m', e, hm'⟩ := h'
      exact Or.inr ⟨m', (congrArg Nat.succ e).trans (Nat.succ_add n1 m').symm, hm'⟩

/-- Staying on the program for n1 steps and then n2 more. -/
theorem inside_seq (P : List Ins) (n1 n2 : Nat) (c : Cfg) (o : Nat) (y : Nat -> List Bool)
    (h1 : Inside P n1 c) (hr : Runs P n1 c.pc c.regs o y) (h2 : Inside P n2 (Cfg.mk o y)) :
    Inside P (n1 + n2) c := by
  intro m hm
  cases split_lt n2 n1 m hm with
  | inl h => exact h1 m h
  | inr h =>
    have ⟨m', e, hm'⟩ := h
    subst e
    rw [run_add]
    have ⟨ins, hi⟩ := h2 m' hm'
    have e2 := (run_eqv P m' (run P n1 c) (Cfg.mk o y) ⟨hr.1, hr.2⟩).1
    exact ⟨ins, by rw [e2]; exact hi⟩

/-- Iterating a tree that jumps back to its own address. -/
theorem loop_run (prog : List Ins) (a : Nat) (T : PT) (hs : Sub prog a (comp T a))
    (I : Nat -> (Nat -> List Bool) -> Prop) (B : Nat)
    (hstep : forall k x, I (k + 1) x ->
      Exists fun y => I k y /\ tgT T x = a /\ (forall r, rgT T x r = y r) /\ stT T x <= B) :
    forall k x, I k x -> Exists fun y => Exists fun n =>
      I 0 y /\ Runs prog n a x a y /\ Inside prog n (Cfg.mk a x) /\ n <= B * k
  | 0, x, h => ⟨x, 0, h, ⟨rfl, fun _ => rfl⟩, fun m hm => False.elim (Nat.not_lt_zero m hm), Nat.zero_le _⟩
  | k + 1, x, h => by
    have ⟨y1, h1, ht, hr, hb⟩ := hstep k x h
    have ⟨⟨r1, r2⟩, in1⟩ := tree_run prog T a x hs
    have R1 : Runs prog (stT T x) a x a y1 := ⟨r1.trans ht, fun i => (r2 i).trans (hr i)⟩
    have ⟨y, n, hy, R2, in2, hn⟩ := loop_run prog a T hs I B hstep k y1 h1
    exact ⟨y, stT T x + n, hy, runs_seq prog _ _ a a a x y1 y R1 R2,
      inside_seq prog _ _ (Cfg.mk a x) a y1 in1 R1 in2,
      Nat.le_trans (Nat.add_le_add hb hn) (Nat.le_of_eq (Nat.add_comm B (B * k)))⟩

/-- y agrees with x off register 18 and the stack registers of the tapes 0 .. nt. -/
def Oth (M : MTM) (x y : Nat -> List Bool) : Prop :=
  forall r, Nat.beq r 18 = false -> (forall j, j <= M.nt -> Nat.beq r (rL j) = false /\ Nat.beq r (rR j) = false) ->
    y r = x r

/-- The bound of one step (Pnp407.one_step). -/
def Bd (M : MTM) : Nat :=
  1 + M.m + (M.w + 2 + (M.w + 2) + (M.w + 2)) * (M.nt + 1) + (M.w + 2) * (M.nt + 1) + M.m

def Inv (M : MTM) (sc : SC) (N : Nat) (x0 : Nat -> List Bool) (k : Nat) (x : Nat -> List Bool) : Prop :=
  Exists fun s => s + k = N /\ Enc M (runS M s sc) x /\ Oth M x0 x

/-- N non-halting steps of the machine on the register machine. -/
theorem mach_run (M : MTM) (root : Nat) (H : List Bool -> PT) (prog : List Ins)
    (hs : Sub prog root (comp (oneT M root H) root)) (sc : SC) (x0 : Nat -> List Bool) (N : Nat)
    (he : Enc M sc x0) (hh : forall s, s < N -> M.halt (runS M s sc).q = false) :
    Exists fun y => Exists fun n => Enc M (runS M N sc) y /\ Oth M x0 y /\
      Runs prog n root x0 root y /\ Inside prog n (Cfg.mk root x0) /\ n <= Bd M * N := by
  have hstep : forall k x, Inv M sc N x0 (k + 1) x ->
      Exists fun y => Inv M sc N x0 k y /\ tgT (oneT M root H) x = root /\
        (forall r, rgT (oneT M root H) x r = y r) /\ stT (oneT M root H) x <= Bd M := by
    intro k x hI
    have ⟨s, hsk, hE, hO⟩ := hI
    have hlt : s < N := by
      rw [← hsk]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.succ_le_succ (Nat.le_add_right s k))
    have ⟨y, hy, hoy, ht, hr, hb⟩ := one_step M root H (runS M s sc) x hE (hh s hlt)
    refine ⟨y, ⟨s + 1, ?_, hy, fun r h1 h2 => (hoy r h1 h2).trans (hO r h1 h2)⟩, ht, hr, hb⟩
    rw [Nat.add_right_comm s 1 k]
    exact hsk
  have h0 : Inv M sc N x0 N x0 := ⟨0, Nat.zero_add N, he, fun _ _ _ => rfl⟩
  have ⟨y, n, ⟨s, hs0, hE, hO⟩, R, hin, hn⟩ := loop_run prog root (oneT M root H) hs (Inv M sc N x0) (Bd M) hstep N x0 h0
  have es : s = N := hs0
  subst es
  exact ⟨y, n, hE, hO, R, hin, hn⟩

end Found.Pnp408

#print axioms Found.Pnp408.split_lt
#print axioms Found.Pnp408.inside_seq
#print axioms Found.Pnp408.loop_run
#print axioms Found.Pnp408.mach_run
