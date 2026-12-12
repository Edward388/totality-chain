/-
  T330 piece 868. found/Pnp868 -- the pc test that hands the pc on (route (a)-2, route R1: after
  the expected next pc Ex has been compared with the pc W read from the next record, the check
  goes on with that pc as the current one; the lockstep loop leaves a copy of it on s2 and the
  copy on s1 is emptied).

  AdvAt: the equality test of Pnp840 at o (c = Ex against W, spares s1 s2) whose yes exit is the
  emptying loop of Pnp861 on s1 at yes (exit E). From c = W = d ones and s1, s2 empty the run
  reaches E within 6 d + 3 steps with c, W, s1 empty, s2 = d ones and the other registers kept
  (adv_run).
    * AdvAt; eq_yes_full, len_trs, adv_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp861
import found.Pnp785

namespace Found.Pnp868

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp832 (lk_run)
open Found.Pnp840 (EqAt)
open Found.Pnp861 (ClrAt clr_run)

theorem eq_yes_full (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs d) :
    Exists fun y => IRuns xs q (5 * d + 2) o x yes y /\ y c = [] /\ y W = [] /\ y s1 = trs d ++ x s1 /\
      y s2 = trs d ++ x s2 /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨y, R, yc, yW, y1, y2, yk⟩ := lk_run xs q o c W s1 s2 (o + 5) no h.lk hcW hc1 hc2 hW1 hW2 h12 0 d x hc hW
  exact ⟨y, iruns_seq xs q _ 1 o (o + 5) yes x y y R (irun1_pop_nil xs q (o + 5) W yes no no h.p5 y yW),
    yc, yW, y1, y2, yk⟩

structure AdvAt (q : List IIns) (o c W s1 s2 yes no E : Nat) : Prop where
  eq : EqAt q o c W s1 s2 yes no
  cl : ClrAt q yes s1 E

theorem len_trs : forall d : Nat, (trs d).length = d
  | 0 => rfl
  | d + 1 => congrArg (fun z => z + 1) (len_trs d)

theorem adv_run (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no E : Nat) (h : AdvAt q o c W s1 s2 yes no E)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (d : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs d) (h1 : x s1 = []) (h2 : x s2 = []) :
    Exists fun y => IRuns xs q (6 * d + 3) o x E y /\ y c = [] /\ y W = [] /\ y s1 = [] /\ y s2 = trs d /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨y1, R1, c1, W1, e1, e2, k1⟩ := eq_yes_full xs q o c W s1 s2 yes no h.eq hcW hc1 hc2 hW1 hW2 h12 d x hc hW
  rw [h1, Found.Pnp785.app_nil'] at e1
  rw [h2, Found.Pnp785.app_nil'] at e2
  obtain ⟨y, R2, ys, yk⟩ := clr_run xs q yes s1 E h.cl (trs d) y1 e1
  rw [len_trs] at R2
  have e : 6 * d + 3 = 5 * d + 2 + (d + 1) := by lib_nat
  refine ⟨y, by rw [e]; exact iruns_seq xs q _ _ o yes E x y1 y R1 R2, ?_, ?_, ys, ?_, ?_⟩
  · rw [yk c hc1]; exact c1
  · rw [yk W hW1]; exact W1
  · rw [yk s2 (beq_symm s1 s2 h12)]; exact e2
  · intro r rc rW r1 r2
    rw [yk r r1]
    exact k1 r rc rW r1 r2

end Found.Pnp868

#print axioms Found.Pnp868.eq_yes_full
#print axioms Found.Pnp868.len_trs
#print axioms Found.Pnp868.adv_run
