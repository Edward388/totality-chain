/-
  T330 piece 877. found/Pnp877 -- the expected next pc for every kind of instruction (route (a)-2,
  route R1: after the fetch and kind branch of Pnp876 each exit steps past the header with one INC
  and then reads the fields and sets the expected next pc, Pnp873 and Pnp874).

  inc_one: one INC block advances the position by one and keeps the rest. KindAt puts, at the five
  exits of the kind branch, one INC and the code of Pnp873 (pop: fields 1, 2, 3; rdx: fields
  2, 3, 4; jmp: field 0 three times) or of Pnp874 (push). If the program string is
  cd ++ (true :: hdrB ins) ++ unAs (flds ins) rest with the position at |cd| + |hdrB ins|, the pc
  register a holds pc ones, O holds encOut ov and the field registers, Ex, tm and t are empty, the
  run from the exit of the kind of ins reaches X with Ex = nextPc pc ov (some ins) ones, a
  unchanged and O, tm, t empty, the position past the fields, and every register outside i, t, O,
  Ex, tm and the field registers kept (kind_run).
    * inc_one, KindAt, KRegs; fresh_le, gen_case, push_case, kind_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp876
import found.Pnp874
import found.Pnp871

namespace Found.Pnp877

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (nextPc)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp844 (hdrB flds)
open Found.Pnp849 (nthN Fresh)
open Found.Pnp859 (tagX)
open Found.Pnp864 (encOut)
open Found.Pnp865 (pick3)
open Found.Pnp873 (ExpAt exp_run)
open Found.Pnp874 (ExpPushAt exp_push_run pick3_same)
open Found.Pnp871 (next_push next_jmp next_pop next_rdx)

theorem inc_one (xs : List (List Bool)) (q : List IIns) (P i t : Nat) (h : IIncChain q P i t 1) (hit : Nat.beq i t = false)
    (x : Nat -> List Bool) (ht : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N P x (P + 7) y /\ binV (y i) = binV (x i) + 1 /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N, y, _, R, yi, yt, yk⟩ := iinc_chainA xs q i t hit 1 P (x i) x h rfl ht
  exact ⟨N, y, R, yi, yt, yk⟩

structure KindAt (q : List IIns) (k i t : Nat) (cs : Nat -> Nat) (O a Ex tm Pp Pj Pr PdF PdT X
    gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T : Nat) : Prop where
  iP : IIncChain q Pp i t 1
  eP : ExpAt q (Pp + 7) k i t cs 4 1 2 3 O Ex tm gaP gbP gcP X
  iR : IIncChain q Pr i t 1
  eR : ExpAt q (Pr + 7) k i t cs 5 2 3 4 O Ex tm gaR gbR gcR X
  iJ : IIncChain q Pj i t 1
  eJ : ExpAt q (Pj + 7) k i t cs 1 0 0 0 O Ex tm gaJ gbJ gcJ X
  iF : IIncChain q PdF i t 1
  eF : ExpPushAt q (PdF + 7) k i t cs 1 O a Ex tm P1F X
  iT : IIncChain q PdT i t 1
  eT : ExpPushAt q (PdT + 7) k i t cs 1 O a Ex tm P1T X

/-- Distinct registers for the kind code. -/
structure KRegs (i t : Nat) (cs : Nat -> Nat) (O a Ex tm : Nat) : Prop where
  it : Nat.beq i t = false
  fi : Fresh cs i 5
  ft : Fresh cs t 5
  hd : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs m) (cs m') = false
  fO : Fresh cs O 5
  fa : Fresh cs a 5
  fE : Fresh cs Ex 5
  fm : Fresh cs tm 5
  Oi : Nat.beq O i = false
  Ot : Nat.beq O t = false
  ai : Nat.beq a i = false
  aT : Nat.beq a t = false
  Ei : Nat.beq Ex i = false
  Et : Nat.beq Ex t = false
  mi : Nat.beq tm i = false
  mt : Nat.beq tm t = false
  Oa : Nat.beq O a = false
  OE : Nat.beq O Ex = false
  Om : Nat.beq O tm = false
  aE : Nat.beq a Ex = false
  am : Nat.beq a tm = false
  Em : Nat.beq Ex tm = false

theorem fresh_le (cs : Nat -> Nat) (r n : Nat) (h : Fresh cs r 5) (hn : n <= 5) : Fresh cs r n :=
  fun m hm => h m (Nat.lt_of_lt_of_le hm hn)

/-- The generic case: one INC, then the field reads and the choice. -/
theorem gen_case (xs : List (List Bool)) (q : List IIns) (P k i t : Nat) (cs : Nat -> Nat)
    (ia ib ic O a Ex tm ga gb gc X : Nat) (l : List Nat) (rest pre : List Bool) (hn : l.length <= 5)
    (hI : IIncChain q P i t 1) (h : ExpAt q (P + 7) k i t cs l.length ia ib ic O Ex tm ga gb gc X)
    (R : KRegs i t cs O a Ex tm) (ha : ia < l.length) (hb : ib < l.length) (hc : ic < l.length)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (ov : Option Bool)
    (x : Nat -> List Bool) (hx : binV (x i) + 1 = pre.length) (ht : x t = [])
    (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (hE : x Ex = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N P x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      y Ex = trs (pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov) /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, R1, i1, t1, k1⟩ := inc_one xs q P i t hI R.it x ht
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r := k1
  obtain ⟨N2, y, R2, i2, t2, _, yE, yO, ym, yk⟩ := exp_run xs q (P + 7) k i t cs ia ib ic O Ex tm ga gb gc X l rest pre h R.it
    (fresh_le cs i _ R.fi hn) (fresh_le cs t _ R.ft hn)
    (fun m m' hm hm' hl => R.hd m m' (Nat.lt_of_lt_of_le hm hn) (Nat.lt_of_lt_of_le hm' hn) hl)
    (fresh_le cs O _ R.fO hn) (fresh_le cs Ex _ R.fE hn) (fresh_le cs tm _ R.fm hn)
    R.Oi R.Ot R.Ei R.Et R.mi R.mt R.OE R.Om R.Em ha hb hc hk ov y1 (by rw [i1]; exact hx) t1
    (fun m hm => by
      rw [kk (cs m) (beq_symm _ _ (R.fi m (Nat.lt_of_lt_of_le hm hn))) (beq_symm _ _ (R.ft m (Nat.lt_of_lt_of_le hm hn)))]
      exact hz m (Nat.lt_of_lt_of_le hm hn))
    (by rw [kk O R.Oi R.Ot]; exact hO) (by rw [kk Ex R.Ei R.Et]; exact hE) (by rw [kk tm R.mi R.mt]; exact hm)
  refine ⟨N1 + N2, y, iruns_seq xs q _ _ P (P + 7) X x y1 y R1 R2, i2, t2, yE, yO, ym, ?_⟩
  intro r ri rt rf rO rE rm
  rw [yk r ri rt (fresh_le cs r _ rf hn) rO rE rm]
  exact kk r ri rt

/-- The push case: one INC, the field read, the emptying of O and pc + 1. -/
theorem push_case (xs : List (List Bool)) (q : List IIns) (P k i t : Nat) (cs : Nat -> Nat)
    (O a Ex tm P1 X : Nat) (l : List Nat) (rest pre : List Bool) (hn : l.length <= 5)
    (hI : IIncChain q P i t 1) (h : ExpPushAt q (P + 7) k i t cs l.length O a Ex tm P1 X)
    (R : KRegs i t cs O a Ex tm) (hk : nthS xs k = some (pre ++ unAs l rest)) (pc : Nat)
    (x : Nat -> List Bool) (hx : binV (x i) + 1 = pre.length) (ht : x t = [])
    (hz : forall m, m < 5 -> x (cs m) = []) (ha : x a = trs pc) (hE : x Ex = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N P x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      y Ex = trs (pc + 1) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, R1, i1, t1, k1⟩ := inc_one xs q P i t hI R.it x ht
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r := k1
  obtain ⟨N2, y, R2, i2, t2, _, yE, ya, yO, ym, yk⟩ := exp_push_run xs q (P + 7) k i t cs O a Ex tm P1 X l rest pre h R.it
    (fresh_le cs i _ R.fi hn) (fresh_le cs t _ R.ft hn)
    (fun m m' hm hm' hl => R.hd m m' (Nat.lt_of_lt_of_le hm hn) (Nat.lt_of_lt_of_le hm' hn) hl)
    (fresh_le cs O _ R.fO hn) (fresh_le cs a _ R.fa hn) (fresh_le cs Ex _ R.fE hn) (fresh_le cs tm _ R.fm hn)
    R.Oi R.Ot R.ai R.aT R.Ei R.Et R.mi R.mt R.Oa R.OE R.Om R.aE R.am R.Em hk pc y1 (by rw [i1]; exact hx) t1
    (fun m hm => by
      rw [kk (cs m) (beq_symm _ _ (R.fi m (Nat.lt_of_lt_of_le hm hn))) (beq_symm _ _ (R.ft m (Nat.lt_of_lt_of_le hm hn)))]
      exact hz m (Nat.lt_of_lt_of_le hm hn))
    (by rw [kk a R.ai R.aT]; exact ha) (by rw [kk Ex R.Ei R.Et]; exact hE) (by rw [kk tm R.mi R.mt]; exact hm)
  refine ⟨N1 + N2, y, iruns_seq xs q _ _ P (P + 7) X x y1 y R1 R2, i2, t2, yE, ya, yO, ym, ?_⟩
  intro r ri rt rf rO ra rE rm
  rw [yk r ri rt (fresh_le cs r _ rf hn) rO ra rE rm]
  exact kk r ri rt

theorem kind_run (xs : List (List Bool)) (q : List IIns) (k i t : Nat) (cs : Nat -> Nat)
    (O a Ex tm Pp Pj Pr PdF PdT X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T : Nat)
    (h : KindAt q k i t cs O a Ex tm Pp Pj Pr PdF PdT X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T)
    (R : KRegs i t cs O a Ex tm) (ins : IIns) (cd rest : List Bool)
    (hk : nthS xs k = some ((cd ++ true :: hdrB ins) ++ unAs (flds ins) rest)) (ov : Option Bool) (pc : Nat)
    (x : Nat -> List Bool) (hx : binV (x i) = cd.length + (hdrB ins).length) (ht : x t = [])
    (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (ha : x a = trs pc) (hE : x Ex = [])
    (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N (tagX Pp Pj Pr PdF PdT ins) x X y /\
      binV (y i) = cd.length + (hdrB ins).length + 1 + lenF (flds ins) /\ y t = [] /\
      y Ex = trs (nextPc pc ov (some ins)) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  have hl : (cd ++ true :: hdrB ins).length = cd.length + (hdrB ins).length + 1 := Found.Pnp763.len_app' _ _
  have hx1 : binV (x i) + 1 = (cd ++ true :: hdrB ins).length := by rw [hl, hx]
  have finish : forall (N : Nat) (y : Nat -> List Bool) (P : Nat) (v : Nat), P = tagX Pp Pj Pr PdF PdT ins ->
      IRuns xs q N P x X y -> binV (y i) = (cd ++ true :: hdrB ins).length + lenF (flds ins) -> y t = [] ->
      y Ex = trs v -> v = nextPc pc ov (some ins) -> y a = trs pc -> y O = [] -> y tm = [] ->
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r) ->
      Exists fun N => Exists fun y => IRuns xs q N (tagX Pp Pj Pr PdF PdT ins) x X y /\
        binV (y i) = cd.length + (hdrB ins).length + 1 + lenF (flds ins) /\ y t = [] /\
        y Ex = trs (nextPc pc ov (some ins)) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
          Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
    intro N y P v hP RR yi yt yE hv ya yO ym yk
    rw [hP] at RR
    rw [hl] at yi
    rw [hv] at yE
    exact ⟨N, y, RR, yi, yt, yE, ya, yO, ym, yk⟩
  have gen := fun (P ia ib ic ga gb gc : Nat) (hn : (flds ins).length <= 5) (hI : IIncChain q P i t 1)
      (hE' : ExpAt q (P + 7) k i t cs (flds ins).length ia ib ic O Ex tm ga gb gc X)
      (h1 : ia < (flds ins).length) (h2 : ib < (flds ins).length) (h3 : ic < (flds ins).length) =>
    gen_case xs q P k i t cs ia ib ic O a Ex tm ga gb gc X (flds ins) rest _ hn hI hE' R h1 h2 h3 hk ov x hx1 ht hz hO hE hm
  have keepA : forall (y : Nat -> List Bool), (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 ->
      Nat.beq r O = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r) -> y a = trs pc := by
    intro y yk
    rw [yk a R.ai R.aT R.fa (beq_symm _ _ R.Oa) R.aE R.am]
    exact ha
  have lt : forall a b : Nat, Nat.ble (a + 1) b = true -> a < b := fun a b hb => Nat.le_of_ble_eq_true hb
  cases ins with
  | base bb =>
    cases bb with
    | push r b =>
      cases b with
      | false =>
        obtain ⟨N, y, RR, yi, yt, yE, ya, yO, ym, yk⟩ := push_case xs q PdF k i t cs O a Ex tm P1F X [r] rest _
          (Nat.le_of_ble_eq_true rfl) h.iF h.eF R hk pc x hx1 ht hz ha hE hm
        exact finish N y PdF (pc + 1) rfl RR yi yt yE (next_push pc r false ov).symm ya yO ym yk
      | true =>
        obtain ⟨N, y, RR, yi, yt, yE, ya, yO, ym, yk⟩ := push_case xs q PdT k i t cs O a Ex tm P1T X [r] rest _
          (Nat.le_of_ble_eq_true rfl) h.iT h.eT R hk pc x hx1 ht hz ha hE hm
        exact finish N y PdT (pc + 1) rfl RR yi yt yE (next_push pc r true ov).symm ya yO ym yk
    | pop r e z w =>
      obtain ⟨N, y, RR, yi, yt, yE, yO, ym, yk⟩ := gen Pp 1 2 3 gaP gbP gcP (Nat.le_of_ble_eq_true rfl) h.iP h.eP
        (lt 1 4 rfl) (lt 2 4 rfl) (lt 3 4 rfl)
      exact finish N y Pp _ rfl RR yi yt yE (next_pop pc r e z w ov).symm (keepA y yk) yO ym
        (fun r ri rt rf rO _ rE rm => yk r ri rt rf rO rE rm)
    | jmp l0 =>
      obtain ⟨N, y, RR, yi, yt, yE, yO, ym, yk⟩ := gen Pj 0 0 0 gaJ gbJ gcJ (Nat.le_of_ble_eq_true rfl) h.iJ h.eJ
        (lt 0 1 rfl) (lt 0 1 rfl) (lt 0 1 rfl)
      exact finish N y Pj _ rfl RR yi yt yE (by rw [pick3_same, next_jmp]) (keepA y yk) yO ym
        (fun r ri rt rf rO _ rE rm => yk r ri rt rf rO rE rm)
  | rdx kk ii e z w =>
    obtain ⟨N, y, RR, yi, yt, yE, yO, ym, yk⟩ := gen Pr 2 3 4 gaR gbR gcR (Nat.le_refl 5) h.iR h.eR
      (lt 2 5 rfl) (lt 3 5 rfl) (lt 4 5 rfl)
    exact finish N y Pr _ rfl RR yi yt yE (next_rdx pc kk ii e z w ov).symm (keepA y yk) yO ym
      (fun r ri rt rf rO _ rE rm => yk r ri rt rf rO rE rm)

end Found.Pnp877

#print axioms Found.Pnp877.inc_one
#print axioms Found.Pnp877.fresh_le
#print axioms Found.Pnp877.gen_case
#print axioms Found.Pnp877.push_case
#print axioms Found.Pnp877.kind_run
