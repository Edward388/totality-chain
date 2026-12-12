/-
  T330 piece 889. found/Pnp889 -- step counts of the choice of the next pc (route (a)-2, route R1:
  the time bound of the streaming check needs explicit counts; the copy with the jump of Pnp865
  takes 7 v + 3 steps, the choice 7 v + 4 for the chosen value v, and the field reads with the
  choice, Pnp873, at most costF l + 6 ones (x i) + 7 v + 4 counted with the position potential).

    * dup_jmpC, pick_runC, exp_runC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp873

namespace Found.Pnp889

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp849 (nthN FieldsR Fresh fieldsR_run)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp864 (encOut pop_out)
open Found.Pnp865 (PickAt pick3)
open Found.Pnp873 (ExpAt)

theorem dup_jmpC (xs : List (List Bool)) (q : List IIns) (g f Ex tm X : Nat) (hd : DupAt q g f Ex tm)
    (hj : inthI q (g + 7) = some (.base (.jmp X))) (hfE : Nat.beq f Ex = false) (hfm : Nat.beq f tm = false)
    (hEm : Nat.beq Ex tm = false) (v : Nat) (x : Nat -> List Bool) (hf : x f = trs v) (hm : x tm = []) :
    Exists fun y => IRuns xs q (7 * v + 3) g x X y /\ y Ex = trs v ++ x Ex /\ y tm = [] /\
      forall r, Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y, R, yf, yE, ym, yk⟩ := dup_run xs q g f Ex tm hd hfE hfm hEm v x hf hm
  refine ⟨y, iruns_seq xs q _ 1 g (g + 7) X x y y R (irun1_jmp xs q (g + 7) X hj y), yE, ym, ?_⟩
  intro r rE rm
  cases e : Nat.beq r f with
  | true => rw [Nat.eq_of_beq_eq_true e, yf, hf]
  | false => exact yk r e rE rm

theorem pick_runC (xs : List (List Bool)) (q : List IIns) (o O fa fb fc Ex tm ga gb gc X : Nat)
    (h : PickAt q o O fa fb fc Ex tm ga gb gc X)
    (hOa : Nat.beq O fa = false) (hOb : Nat.beq O fb = false) (hOc : Nat.beq O fc = false)
    (hOE : Nat.beq O Ex = false) (hOm : Nat.beq O tm = false) (hEm : Nat.beq Ex tm = false)
    (haE : Nat.beq fa Ex = false) (ham : Nat.beq fa tm = false) (hbE : Nat.beq fb Ex = false)
    (hbm : Nat.beq fb tm = false) (hcE : Nat.beq fc Ex = false) (hcm : Nat.beq fc tm = false)
    (va vb vc : Nat) (ov : Option Bool) (x : Nat -> List Bool) (hO : x O = encOut ov)
    (ha : x fa = trs va) (hb : x fb = trs vb) (hc : x fc = trs vc) (hm : x tm = []) :
    Exists fun y => IRuns xs q (7 * pick3 va vb vc ov + 4) o x X y /\ y Ex = trs (pick3 va vb vc ov) ++ x Ex /\ y O = [] /\
      y tm = [] /\
      forall r, Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨y1, R1, y1O, k1⟩ := pop_out xs q o O ga gb gc h.pp ov x hO
  have k1' : forall r, Nat.beq O r = false -> y1 r = x r := fun r hr => k1 r (beq_symm O r hr)
  have fin : forall (g f v : Nat), DupAt q g f Ex tm -> inthI q (g + 7) = some (.base (.jmp X)) ->
      Nat.beq O f = false -> Nat.beq f Ex = false -> Nat.beq f tm = false -> x f = trs v ->
      IRuns xs q 1 o x g y1 ->
      Exists fun y => IRuns xs q (7 * v + 4) o x X y /\ y Ex = trs v ++ x Ex /\ y O = [] /\ y tm = [] /\
        forall r, Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
    intro g f v hd hj hOf hfE hfm hf R0
    obtain ⟨y, R, yE, ym, yk⟩ := dup_jmpC xs q g f Ex tm X hd hj hfE hfm hEm v y1 (by rw [k1' f hOf]; exact hf)
      (by rw [k1' tm hOm]; exact hm)
    have e : 7 * v + 4 = 1 + (7 * v + 3) := by lib_nat
    refine ⟨y, by rw [e]; exact iruns_seq xs q 1 _ o g X x y1 y R0 R, by rw [yE, k1' Ex hOE], ?_, ym, ?_⟩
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

theorem exp_runC (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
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
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= costF l + 6 * ones (x i) + (7 * pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov + 4) /\
      IRuns xs q N o x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, m < l.length -> y (cs m) = trs (nthN l m)) /\
      y Ex = trs (pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov) /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r l.length -> Nat.beq r O = false ->
        Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, c1, k1⟩ := fieldsR_run xs q k i t hit rest l cs o pre x h.fr fi ft hd hk hx ht
  have cz : forall m, m < l.length -> y1 (cs m) = trs (nthN l m) := fun m hm => by
    rw [c1 m hm, hz m hm, Found.Pnp785.app_nil']
  have kO : y1 O = x O := k1 O hOi hOt fO
  have kE : y1 Ex = x Ex := k1 Ex hEi hEt fE
  have km : y1 tm = x tm := k1 tm hmi hmt fm
  obtain ⟨y, R2, yE, yO, ym, yk⟩ := pick_runC xs q (o + 17 * l.length) O (cs ia) (cs ib) (cs ic) Ex tm ga gb gc X h.pk
    (fO ia ha) (fO ib hb) (fO ic hc) hOE hOm hEm (beq_symm _ _ (fE ia ha)) (beq_symm _ _ (fm ia ha))
    (beq_symm _ _ (fE ib hb)) (beq_symm _ _ (fm ib hb)) (beq_symm _ _ (fE ic hc)) (beq_symm _ _ (fm ic hc))
    (nthN l ia) (nthN l ib) (nthN l ic) ov y1 (by rw [kO]; exact hO) (cz ia ha) (cz ib hb) (cz ic hc) (by rw [km]; exact hm)
  have kk : forall r, Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = y1 r := yk
  have yi : y i = y1 i := kk i (beq_symm _ _ hOi) (beq_symm _ _ hEi) (beq_symm _ _ hmi)
  refine ⟨N1 + (7 * pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov + 4), y, ?_, iruns_seq xs q _ _ o _ X x y1 y R1 R2, ?_, ?_, ?_, ?_, yO, ym, ?_⟩
  · rw [yi]
    have e : N1 + (7 * pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov + 4) + 6 * ones (y1 i) =
        N1 + 6 * ones (y1 i) + (7 * pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov + 4) := by lib_nat
    rw [e]
    exact Nat.add_le_add_right b1 _
  · rw [kk i (beq_symm _ _ hOi) (beq_symm _ _ hEi) (beq_symm _ _ hmi)]; exact i1
  · rw [kk t (beq_symm _ _ hOt) (beq_symm _ _ hEt) (beq_symm _ _ hmt)]; exact t1
  · intro m hm
    rw [kk (cs m) (beq_symm _ _ (fO m hm)) (beq_symm _ _ (fE m hm)) (beq_symm _ _ (fm m hm))]
    exact cz m hm
  · rw [yE, kE, hE, Found.Pnp785.app_nil']
  · intro r ri rt rf rO rE rm
    rw [kk r rO rE rm]
    exact k1 r ri rt rf

end Found.Pnp889

#print axioms Found.Pnp889.dup_jmpC
#print axioms Found.Pnp889.pick_runC
#print axioms Found.Pnp889.exp_runC
