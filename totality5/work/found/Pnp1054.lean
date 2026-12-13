/-
  T330 piece 1054. found/Pnp1054 -- the expected next pc at the push exit within a step bound (route
  (a)-2, route R1, the time count (viii): Pnp874 is the field reads of Pnp849 (costF l plus 6 ones
  of the old position less 6 ones of the new), the clear of the output register (its length plus
  one) and the pc + 1 setting of Pnp867 (7 pc + 4 steps)).

  push_arith: the sum. exp_push_runB: exp_push_run with
  N + 6 ones (y i) <= costF l + 6 ones (x i) + (|x O| + 1) + (7 pc + 4).
    * push_arith, exp_push_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp874

namespace Found.Pnp1054

open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp849 (nthN FieldsR Fresh fieldsR_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp865 (pick3)
open Found.Pnp867 (SucSetAt sucset_run)
open Found.Pnp874 (ExpPushAt)

theorem push_arith (N1 a o F L P : Nat) (h1 : N1 + 6 * a <= F + 6 * o) :
    N1 + (L + 1) + P + 6 * a <= F + 6 * o + (L + 1) + P := by
  have e : N1 + (L + 1) + P + 6 * a = (N1 + 6 * a) + (L + 1) + P := by lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _

theorem exp_push_runB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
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
    Exists fun N => Exists fun y =>
      N + 6 * ones (y i) <= costF l + 6 * ones (x i) + ((x O).length + 1) + (7 * pc + 4) /\
      IRuns xs q N o x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, m < l.length -> y (cs m) = trs (nthN l m)) /\
      y Ex = trs (pc + 1) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r l.length -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, c1, k1⟩ := fieldsR_run xs q k i t hit rest l cs o pre x h.fr fi ft hd hk hx ht
  obtain ⟨y2, R2, y2O, k2⟩ := clr_run xs q (o + 17 * l.length) O P1 h.cl (y1 O) y1 rfl
  obtain ⟨y, R3, yE, ya, ym, k3⟩ := sucset_run xs q P1 a Ex tm X h.sc haE ham hEm pc y2
    (by rw [k2 a (beq_symm _ _ hOa), k1 a hai hat fa]; exact ha)
    (by rw [k2 Ex (beq_symm _ _ hOE), k1 Ex hEi hEt fE]; exact hE)
    (by rw [k2 tm (beq_symm _ _ hOm), k1 tm hmi hmt fm]; exact hm)
  have kk : forall r, Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> Nat.beq r O = false ->
      y r = y1 r := fun r ra rE rm rO => by rw [k3 r ra rE rm]; exact k2 r rO
  have yi : y i = y1 i := kk i (beq_symm _ _ hai) (beq_symm _ _ hEi) (beq_symm _ _ hmi) (beq_symm _ _ hOi)
  have yO : (y1 O).length = (x O).length := by rw [k1 O hOi hOt fO]
  refine ⟨_, y, ?_, iruns_seq xs q _ _ o P1 X x y2 y (iruns_seq xs q _ _ o _ P1 x y1 y2 R1 R2) R3, ?_, ?_, ?_, yE, ya, ?_, ym, ?_⟩
  · rw [yi, yO]
    exact push_arith _ _ _ _ _ _ b1
  · rw [kk i (beq_symm _ _ hai) (beq_symm _ _ hEi) (beq_symm _ _ hmi) (beq_symm _ _ hOi)]; exact i1
  · rw [kk t (beq_symm _ _ hat) (beq_symm _ _ hEt) (beq_symm _ _ hmt) (beq_symm _ _ hOt)]; exact t1
  · intro m hm
    rw [kk (cs m) (beq_symm _ _ (fa m hm)) (beq_symm _ _ (fE m hm)) (beq_symm _ _ (fm m hm)) (beq_symm _ _ (fO m hm)),
      c1 m hm, hz m hm, Found.Pnp785.app_nil']
  · rw [k3 O hOa hOE hOm]; exact y2O
  · intro r ri rt rf rO ra rE rm
    rw [kk r ra rE rm rO]
    exact k1 r ri rt rf

end Found.Pnp1054

#print axioms Found.Pnp1054.push_arith
#print axioms Found.Pnp1054.exp_push_runB
