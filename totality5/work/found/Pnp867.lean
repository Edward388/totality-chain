/-
  T330 piece 867. found/Pnp867 -- the expected next pc of a push (route (a)-2, route R1: after a
  push the next pc is pc + 1; the pc of the current record, kept in unary on a, is copied onto Ex
  and one more 1 is pushed).

  SucSetAt: the copy of Pnp850 at o (a onto Ex, spare tm; exit o + 7), a push of 1 on Ex at o + 7
  and a jump to X at o + 8. From a = d ones, Ex and tm empty, the run reaches X within 7 d + 4 steps
  with Ex = d + 1 ones, a unchanged, tm empty and the other registers kept (sucset_run). The jmp case
  is the copy of field 0, Pnp865.dup_jmp.
    * SucSetAt; sucset_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp865

namespace Found.Pnp867

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)

structure SucSetAt (q : List IIns) (o a Ex tm X : Nat) : Prop where
  dp : DupAt q o a Ex tm
  ps : inthI q (o + 7) = some (.base (.push Ex true))
  jx : inthI q (o + 7 + 1) = some (.base (.jmp X))

theorem sucset_run (xs : List (List Bool)) (q : List IIns) (o a Ex tm X : Nat) (h : SucSetAt q o a Ex tm X)
    (haE : Nat.beq a Ex = false) (ham : Nat.beq a tm = false) (hEm : Nat.beq Ex tm = false)
    (d : Nat) (x : Nat -> List Bool) (ha : x a = trs d) (hE : x Ex = []) (hm : x tm = []) :
    Exists fun y => IRuns xs q (7 * d + 4) o x X y /\ y Ex = trs (d + 1) /\ y a = trs d /\ y tm = [] /\
      forall r, Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y1, R1, a1, E1, m1, k1⟩ := dup_run xs q o a Ex tm h.dp haE ham hEm d x ha hm
  have r2 := irun1_push xs q (o + 7) Ex true h.ps y1
  let y2 := upd y1 Ex (true :: y1 Ex)
  have r3 := irun1_jmp xs q (o + 7 + 1) X h.jx y2
  have e4 : 7 * d + 4 = 7 * d + 2 + 1 + 1 := rfl
  refine ⟨y2, by rw [e4]; exact iruns_seq xs q _ 1 o (o + 7 + 1) X x y2 y2 (iruns_seq xs q _ 1 o (o + 7) _ x y1 y2 R1 r2) r3,
    ?_, ?_, ?_, ?_⟩
  · show upd y1 Ex (true :: y1 Ex) Ex = _
    rw [upd_same, E1, hE, Found.Pnp785.app_nil']
    rfl
  · show upd y1 Ex (true :: y1 Ex) a = _
    rw [upd_other y1 Ex a _ haE, a1]
  · show upd y1 Ex (true :: y1 Ex) tm = _
    rw [upd_other y1 Ex tm _ (beq_symm Ex tm hEm), m1]
  · intro r ra rE rm
    show upd y1 Ex (true :: y1 Ex) r = _
    rw [upd_other y1 Ex r _ rE]
    exact k1 r ra rE rm

end Found.Pnp867

#print axioms Found.Pnp867.sucset_run
