/-
  T330 piece 865. found/Pnp865 -- choosing the expected next pc by the stored output (route (a)-2,
  route R1: for a pop or rdx the next pc is one of three fields, chosen by the output; after a pop
  of the output register O the chosen field register is copied onto Ex).

  PickAt: a pop of O at o with exits ga, gb, gc; a copy (Pnp850) of fa, fb or fc onto Ex at each of
  them (exits ga + 7, gb + 7, gc + 7) and a jump to X there. With O = encOut ov and the three field
  registers holding va, vb, vc ones, the run reaches X with Ex = (the chosen value) ones on top of
  its old contents, O empty, the field registers unchanged, the spare tm empty and the other
  registers kept (pick_run).
    * pick3, PickAt; dup_jmp, pick_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp864
import found.Pnp850

namespace Found.Pnp865

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp855 (outX)
open Found.Pnp864 (encOut pop_out)

def pick3 (va vb vc : Nat) : Option Bool -> Nat
  | none => va
  | some false => vb
  | some true => vc

structure PickAt (q : List IIns) (o O fa fb fc Ex tm ga gb gc X : Nat) : Prop where
  pp : inthI q o = some (.base (.pop O ga gb gc))
  da : DupAt q ga fa Ex tm
  ja : inthI q (ga + 7) = some (.base (.jmp X))
  db : DupAt q gb fb Ex tm
  jb : inthI q (gb + 7) = some (.base (.jmp X))
  dc : DupAt q gc fc Ex tm
  jc : inthI q (gc + 7) = some (.base (.jmp X))

/-- A copy of register f onto Ex and a jump to X. -/
theorem dup_jmp (xs : List (List Bool)) (q : List IIns) (g f Ex tm X : Nat) (hd : DupAt q g f Ex tm)
    (hj : inthI q (g + 7) = some (.base (.jmp X))) (hfE : Nat.beq f Ex = false) (hfm : Nat.beq f tm = false)
    (hEm : Nat.beq Ex tm = false) (v : Nat) (x : Nat -> List Bool) (hf : x f = trs v) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N g x X y /\ y Ex = trs v ++ x Ex /\ y tm = [] /\
      forall r, Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y, R, yf, yE, ym, yk⟩ := dup_run xs q g f Ex tm hd hfE hfm hEm v x hf hm
  refine ⟨_, y, iruns_seq xs q _ 1 g (g + 7) X x y y R (irun1_jmp xs q (g + 7) X hj y), yE, ym, ?_⟩
  intro r rE rm
  cases e : Nat.beq r f with
  | true => rw [Nat.eq_of_beq_eq_true e, yf, hf]
  | false => exact yk r e rE rm

theorem pick_run (xs : List (List Bool)) (q : List IIns) (o O fa fb fc Ex tm ga gb gc X : Nat)
    (h : PickAt q o O fa fb fc Ex tm ga gb gc X)
    (hOa : Nat.beq O fa = false) (hOb : Nat.beq O fb = false) (hOc : Nat.beq O fc = false)
    (hOE : Nat.beq O Ex = false) (hOm : Nat.beq O tm = false) (hEm : Nat.beq Ex tm = false)
    (haE : Nat.beq fa Ex = false) (ham : Nat.beq fa tm = false) (hbE : Nat.beq fb Ex = false)
    (hbm : Nat.beq fb tm = false) (hcE : Nat.beq fc Ex = false) (hcm : Nat.beq fc tm = false)
    (va vb vc : Nat) (ov : Option Bool) (x : Nat -> List Bool) (hO : x O = encOut ov)
    (ha : x fa = trs va) (hb : x fb = trs vb) (hc : x fc = trs vc) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x X y /\ y Ex = trs (pick3 va vb vc ov) ++ x Ex /\ y O = [] /\
      y tm = [] /\
      forall r, Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y1, R1, y1O, k1⟩ := pop_out xs q o O ga gb gc h.pp ov x hO
  have k1' : forall r, Nat.beq O r = false -> y1 r = x r := fun r hr => k1 r (beq_symm O r hr)
  have fin : forall (g f v : Nat), DupAt q g f Ex tm -> inthI q (g + 7) = some (.base (.jmp X)) ->
      Nat.beq O f = false -> Nat.beq f Ex = false -> Nat.beq f tm = false -> x f = trs v ->
      IRuns xs q 1 o x g y1 ->
      Exists fun N => Exists fun y => IRuns xs q N o x X y /\ y Ex = trs v ++ x Ex /\ y O = [] /\ y tm = [] /\
        forall r, Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
    intro g f v hd hj hOf hfE hfm hf R0
    obtain ⟨N, y, R, yE, ym, yk⟩ := dup_jmp xs q g f Ex tm X hd hj hfE hfm hEm v y1 (by rw [k1' f hOf]; exact hf)
      (by rw [k1' tm hOm]; exact hm)
    refine ⟨1 + N, y, iruns_seq xs q 1 N o g X x y1 y R0 R, by rw [yE, k1' Ex hOE], ?_, ym, ?_⟩
    · rw [yk O hOE hOm]; exact y1O
    · intro r rO rE rm
      rw [yk r rE rm]
      exact k1 r rO
  cases ov with
  | none => exact fin ga fa va h.da h.ja hOa haE ham ha R1
  | some b =>
    cases b with
    | false => exact fin gb fb vb h.db h.jb hOb hbE hbm hb R1
    | true => exact fin gc fc vc h.dc h.jc hOc hcE hcm hc R1

end Found.Pnp865

#print axioms Found.Pnp865.dup_jmp
#print axioms Found.Pnp865.pick_run
