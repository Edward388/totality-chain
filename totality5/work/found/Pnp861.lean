/-
  T330 piece 861. found/Pnp861 -- emptying a register; the pc + 1 test (route (a)-2, route R1: the
  check of a push step compares the next pc with pc + 1, and work registers are emptied between
  steps).

  ClrAt q o a e: a pop of a at o that goes back to o on either bit and to e when a is empty. From
  a of length d it reaches e within d + 1 steps with a empty and the rest kept (clr_run). SucEqAt:
  a push of 1 on c at o and the equality test of Pnp840 at o + 1. From c = d ones and W = d' ones
  it reaches yes when d' = d + 1 (suc_yes) and no otherwise (suc_no_gt, suc_no_lt).
    * ClrAt, SucEqAt; clr_run, suc_push, suc_yes, suc_no_gt, suc_no_lt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp840

namespace Found.Pnp861

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp840 (EqAt Keeps eq_yes eq_gt eq_lt)

structure ClrAt (q : List IIns) (o a e : Nat) : Prop where
  pp : inthI q o = some (.base (.pop a e o o))

theorem clr_run (xs : List (List Bool)) (q : List IIns) (o a e : Nat) (h : ClrAt q o a e) :
    forall (l : List Bool) (x : Nat -> List Bool), x a = l ->
      Exists fun y => IRuns xs q (l.length + 1) o x e y /\ y a = [] /\ forall r, Nat.beq r a = false -> y r = x r
  | [], x, ha => ⟨x, irun1_pop_nil xs q o a e o o h.pp x ha, ha, fun _ _ => rfl⟩
  | b :: l, x, ha => by
    have r0 := irun1_pop_cons xs q o a e o o h.pp x b l ha
    have r0' : IRuns xs q 1 o x o (upd x a l) := by cases b <;> exact r0
    obtain ⟨y, R, ya, yk⟩ := clr_run xs q o a e h l (upd x a l) (upd_same x a l)
    refine ⟨y, ?_, ya, fun r hr => by rw [yk r hr]; exact upd_other x a r _ hr⟩
    have e1 : (b :: l).length + 1 = 1 + (l.length + 1) := by
      show l.length + 1 + 1 = 1 + (l.length + 1)
      rw [Nat.add_comm 1 (l.length + 1)]
    rw [e1]
    exact iruns_seq xs q 1 _ o o e x (upd x a l) y r0' R

structure SucEqAt (q : List IIns) (o c W s1 s2 yes no : Nat) : Prop where
  ps : inthI q o = some (.base (.push c true))
  eq : EqAt q (o + 1) c W s1 s2 yes no

theorem suc_push (xs : List (List Bool)) (q : List IIns) (o c : Nat) (h : inthI q o = some (.base (.push c true)))
    (d : Nat) (x : Nat -> List Bool) (hc : x c = trs d) :
    IRuns xs q 1 o x (o + 1) (upd x c (trs (d + 1))) := by
  have := irun1_push xs q o c true h x
  rw [hc] at this
  exact this

theorem suc_yes (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : SucEqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs (d + 1)) :
    Exists fun N => Exists fun y => IRuns xs q N o x yes y /\ Keeps x y c W s1 s2 := by
  let x1 := upd x c (trs (d + 1))
  obtain ⟨y, R, yk⟩ := eq_yes xs q (o + 1) c W s1 s2 yes no h.eq hcW hc1 hc2 hW1 hW2 h12 (d + 1) x1
    (upd_same x c _) (by show upd x c (trs (d + 1)) W = _; rw [upd_other x c W _ (beq_symm c W hcW)]; exact hW)
  refine ⟨_, y, iruns_seq xs q 1 _ o (o + 1) yes x x1 y (suc_push xs q o c h.ps d x hc) R, ?_⟩
  intro r rc rW r1 r2
  rw [yk r rc rW r1 r2]
  exact upd_other x c r _ rc

theorem suc_no_gt (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : SucEqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d m : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs (d + 1 + (m + 1))) :
    Exists fun N => Exists fun y => IRuns xs q N o x no y /\ Keeps x y c W s1 s2 := by
  let x1 := upd x c (trs (d + 1))
  obtain ⟨y, R, yk⟩ := eq_gt xs q (o + 1) c W s1 s2 yes no h.eq hcW hc1 hc2 hW1 hW2 h12 (d + 1) m x1
    (upd_same x c _) (by show upd x c (trs (d + 1)) W = _; rw [upd_other x c W _ (beq_symm c W hcW)]; exact hW)
  refine ⟨_, y, iruns_seq xs q 1 _ o (o + 1) no x x1 y (suc_push xs q o c h.ps d x hc) R, ?_⟩
  intro r rc rW r1 r2
  rw [yk r rc rW r1 r2]
  exact upd_other x c r _ rc

theorem suc_no_lt (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : SucEqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d' m : Nat) (x : Nat -> List Bool) (hc : x c = trs (d' + m)) (hW : x W = trs d') :
    Exists fun N => Exists fun y => IRuns xs q N o x no y /\ Keeps x y c W s1 s2 := by
  let x1 := upd x c (trs (d' + m + 1))
  obtain ⟨y, R, yk⟩ := eq_lt xs q (o + 1) c W s1 s2 yes no h.eq hcW hc1 hc2 hW1 hW2 h12 d' m x1
    (upd_same x c _) (by show upd x c (trs (d' + m + 1)) W = _; rw [upd_other x c W _ (beq_symm c W hcW)]; exact hW)
  refine ⟨_, y, iruns_seq xs q 1 _ o (o + 1) no x x1 y (suc_push xs q o c h.ps (d' + m) x hc) R, ?_⟩
  intro r rc rW r1 r2
  rw [yk r rc rW r1 r2]
  exact upd_other x c r _ rc

end Found.Pnp861

#print axioms Found.Pnp861.clr_run
#print axioms Found.Pnp861.suc_push
#print axioms Found.Pnp861.suc_yes
#print axioms Found.Pnp861.suc_no_gt
#print axioms Found.Pnp861.suc_no_lt
