/-
  T330 piece 874. found/Pnp874 -- the expected next pc at the push and jmp exits (route (a)-2,
  route R1: a jmp is the choice of Pnp873 with the same field three times; a push reads its one
  field, empties the stored output and sets pc + 1 from the pc register).

  pick3_same: pick3 v v v o = v. ExpPushAt: the field reads of Pnp849 at o (n fields, exit
  o + 17 n), the emptying loop of Pnp861 on O at o + 17 n (exit P1), and the pc + 1 setting of
  Pnp867 at P1 (pc register a onto Ex, exit X). With a = pc ones and the other conditions of
  Pnp873, the run reaches X with the fields on cs m, Ex = pc + 1 ones, a unchanged, O and tm empty
  and the other registers kept (exp_push_run).
    * pick3_same, ExpPushAt; exp_push_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp873
import found.Pnp867
import found.Pnp861

namespace Found.Pnp874

open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp849 (nthN FieldsR Fresh fieldsR_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp865 (pick3)
open Found.Pnp867 (SucSetAt sucset_run)

theorem pick3_same (v : Nat) : forall o : Option Bool, pick3 v v v o = v
  | none => rfl
  | some false => rfl
  | some true => rfl

structure ExpPushAt (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat) (n O a Ex tm P1 X : Nat) : Prop where
  fr : FieldsR q o k i t cs n
  cl : ClrAt q (o + 17 * n) O P1
  sc : SucSetAt q P1 a Ex tm X

theorem exp_push_run (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (O a Ex tm P1 X : Nat) (l : List Nat) (rest pre : List Bool)
    (h : ExpPushAt q o k i t cs l.length O a Ex tm P1 X) (hit : Nat.beq i t = false)
    (fi : Fresh cs i l.length) (ft : Fresh cs t l.length)
    (hd : forall m m', m < l.length -> m' < l.length -> m' < m -> Nat.beq (cs m) (cs m') = false)
    (fO : Fresh cs O l.length) (fa : Fresh cs a l.length) (fE : Fresh cs Ex l.length) (fm : Fresh cs tm l.length)
    (hOi : Nat.beq O i = false) (hOt : Nat.beq O t = false) (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)
    (hEi : Nat.beq Ex i = false) (hEt : Nat.beq Ex t = false) (hmi : Nat.beq tm i = false) (hmt : Nat.beq tm t = false)
    (hOa : Nat.beq O a = false) (hOE : Nat.beq O Ex = false) (hOm : Nat.beq O tm = false)
    (haE : Nat.beq a Ex = false) (ham : Nat.beq a tm = false) (hEm : Nat.beq Ex tm = false)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (pc : Nat)
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = [])
    (hz : forall m, m < l.length -> x (cs m) = []) (ha : x a = trs pc)
    (hE : x Ex = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, m < l.length -> y (cs m) = trs (nthN l m)) /\
      y Ex = trs (pc + 1) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r l.length -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, _, R1, i1, t1, c1, k1⟩ := fieldsR_run xs q k i t hit rest l cs o pre x h.fr fi ft hd hk hx ht
  obtain ⟨y2, R2, y2O, k2⟩ := clr_run xs q (o + 17 * l.length) O P1 h.cl (y1 O) y1 rfl
  obtain ⟨y, R3, yE, ya, ym, k3⟩ := sucset_run xs q P1 a Ex tm X h.sc haE ham hEm pc y2
    (by rw [k2 a (beq_symm _ _ hOa), k1 a hai hat fa]; exact ha)
    (by rw [k2 Ex (beq_symm _ _ hOE), k1 Ex hEi hEt fE]; exact hE)
    (by rw [k2 tm (beq_symm _ _ hOm), k1 tm hmi hmt fm]; exact hm)
  have kk : forall r, Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> Nat.beq r O = false ->
      y r = y1 r := fun r ra rE rm rO => by rw [k3 r ra rE rm]; exact k2 r rO
  refine ⟨_, y, iruns_seq xs q _ _ o P1 X x y2 y (iruns_seq xs q _ _ o _ P1 x y1 y2 R1 R2) R3, ?_, ?_, ?_, yE, ya, ?_, ym, ?_⟩
  · rw [kk i (beq_symm _ _ hai) (beq_symm _ _ hEi) (beq_symm _ _ hmi) (beq_symm _ _ hOi)]; exact i1
  · rw [kk t (beq_symm _ _ hat) (beq_symm _ _ hEt) (beq_symm _ _ hmt) (beq_symm _ _ hOt)]; exact t1
  · intro m hm
    rw [kk (cs m) (beq_symm _ _ (fa m hm)) (beq_symm _ _ (fE m hm)) (beq_symm _ _ (fm m hm)) (beq_symm _ _ (fO m hm)),
      c1 m hm, hz m hm, Found.Pnp785.app_nil']
  · rw [k3 O hOa hOE hOm]; exact y2O
  · intro r ri rt rf rO ra rE rm
    rw [kk r ra rE rm rO]
    exact k1 r ri rt rf

end Found.Pnp874

#print axioms Found.Pnp874.pick3_same
#print axioms Found.Pnp874.exp_push_run
