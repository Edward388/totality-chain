/-
  T330 piece 873. found/Pnp873 -- reading the fields and choosing the next pc (route (a)-2, route
  R1: at the pop and rdx exits of the kind branch the fields of the instruction are read into
  their registers (Pnp849) and the expected next pc is chosen among three of them by the stored
  output (Pnp865)).

  ExpAt: the field reads of Pnp849 for a list of n fields at o (registers cs 0, ..., cs (n - 1),
  exit o + 17 n) and the choice of Pnp865 at o + 17 n over cs ia, cs ib, cs ic (exit X). If string
  k is pre ++ unAs l rest with |l| = n, the position is |pre|, the field registers, Ex and tm are
  empty and O holds encOut ov, the run reaches X with cs m = (field m) ones for m < n,
  Ex = pick3 (field ia) (field ib) (field ic) ov ones, O and tm empty, t empty, the position at
  |pre| + lenF l and every register outside i, t, O, Ex, tm and the cs m kept (exp_run).
    * ExpAt; exp_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp849
import found.Pnp865
import found.Pnp785

namespace Found.Pnp873

open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp849 (nthN FieldsR Fresh fieldsR_run)
open Found.Pnp864 (encOut)
open Found.Pnp865 (PickAt pick3 pick_run)

structure ExpAt (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat) (n ia ib ic O Ex tm ga gb gc X : Nat) : Prop where
  fr : FieldsR q o k i t cs n
  pk : PickAt q (o + 17 * n) O (cs ia) (cs ib) (cs ic) Ex tm ga gb gc X

theorem exp_run (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (ia ib ic O Ex tm ga gb gc X : Nat) (l : List Nat) (rest pre : List Bool)
    (h : ExpAt q o k i t cs l.length ia ib ic O Ex tm ga gb gc X) (hit : Nat.beq i t = false)
    (fi : Fresh cs i l.length) (ft : Fresh cs t l.length)
    (hd : forall m m', m < l.length -> m' < l.length -> m' < m -> Nat.beq (cs m) (cs m') = false)
    (fO : Fresh cs O l.length) (fE : Fresh cs Ex l.length) (fm : Fresh cs tm l.length)
    (hOi : Nat.beq O i = false) (hOt : Nat.beq O t = false) (hEi : Nat.beq Ex i = false) (hEt : Nat.beq Ex t = false)
    (hmi : Nat.beq tm i = false) (hmt : Nat.beq tm t = false)
    (hOE : Nat.beq O Ex = false) (hOm : Nat.beq O tm = false) (hEm : Nat.beq Ex tm = false)
    (ha : ia < l.length) (hb : ib < l.length) (hc : ic < l.length)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (ov : Option Bool)
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = [])
    (hz : forall m, m < l.length -> x (cs m) = []) (hO : x O = encOut ov) (hE : x Ex = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, m < l.length -> y (cs m) = trs (nthN l m)) /\
      y Ex = trs (pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov) /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r l.length -> Nat.beq r O = false ->
        Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, _, R1, i1, t1, c1, k1⟩ := fieldsR_run xs q k i t hit rest l cs o pre x h.fr fi ft hd hk hx ht
  have cz : forall m, m < l.length -> y1 (cs m) = trs (nthN l m) := fun m hm => by
    rw [c1 m hm, hz m hm, Found.Pnp785.app_nil']
  have kO : y1 O = x O := k1 O hOi hOt fO
  have kE : y1 Ex = x Ex := k1 Ex hEi hEt fE
  have km : y1 tm = x tm := k1 tm hmi hmt fm
  obtain ⟨N2, y, R2, yE, yO, ym, yk⟩ := pick_run xs q (o + 17 * l.length) O (cs ia) (cs ib) (cs ic) Ex tm ga gb gc X h.pk
    (fO ia ha) (fO ib hb) (fO ic hc) hOE hOm hEm (beq_symm _ _ (fE ia ha)) (beq_symm _ _ (fm ia ha))
    (beq_symm _ _ (fE ib hb)) (beq_symm _ _ (fm ib hb)) (beq_symm _ _ (fE ic hc)) (beq_symm _ _ (fm ic hc))
    (nthN l ia) (nthN l ib) (nthN l ic) ov y1 (by rw [kO]; exact hO) (cz ia ha) (cz ib hb) (cz ic hc) (by rw [km]; exact hm)
  have kk : forall r, Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = y1 r := yk
  refine ⟨N1 + N2, y, iruns_seq xs q _ _ o _ X x y1 y R1 R2, ?_, ?_, ?_, ?_, yO, ym, ?_⟩
  · rw [kk i (beq_symm _ _ hOi) (beq_symm _ _ hEi) (beq_symm _ _ hmi)]; exact i1
  · rw [kk t (beq_symm _ _ hOt) (beq_symm _ _ hEt) (beq_symm _ _ hmt)]; exact t1
  · intro m hm
    rw [kk (cs m) (beq_symm _ _ (fO m hm)) (beq_symm _ _ (fE m hm)) (beq_symm _ _ (fm m hm))]
    exact cz m hm
  · rw [yE, kE, hE, Found.Pnp785.app_nil']
  · intro r ri rt rf rO rE rm
    rw [kk r rO rE rm]
    exact k1 r ri rt rf

end Found.Pnp873

#print axioms Found.Pnp873.exp_run
