/-
  T330 piece 1055. found/Pnp1055 -- the kind code of the pc check within a step bound (route (a)-2,
  route R1, the time count (viii): at each exit of the kind branch one INC (9 steps plus 6 ones of
  the old position less 6 of the new, Pnp819) and the code of Pnp873 (Pnp1052) or of Pnp874
  (Pnp1054); so the kind code of Pnp877 costs at most
  kB ins pc ov = 9 + costF (flds ins) + 7 (next pc) + 7 pc + 6 steps plus 6 ones of the old position
  less 6 of the new); the field registers then hold at most lenF (flds ins) ones each.

  inc_oneB, gen_caseB, push_caseB, kind_runB: Pnp877 with the bounds. kB: the bound.
    * kB, encOut_len, sum_arith, sum_arith2, kB_gen, kB_push, nthN_le, cs_bound, inc_oneB, gen_caseB, push_caseB, kind_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp877
import found.Pnp1052
import found.Pnp1054
import found.Pnp453
import found.Pnp868

namespace Found.Pnp1055

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (nextPc)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF costF)
open Found.Pnp844 (hdrB flds)
open Found.Pnp849 (nthN Fresh)
open Found.Pnp859 (tagX)
open Found.Pnp864 (encOut)
open Found.Pnp865 (pick3)
open Found.Pnp873 (ExpAt)
open Found.Pnp874 (ExpPushAt pick3_same)
open Found.Pnp871 (next_push next_jmp next_pop next_rdx)
open Found.Pnp877 (KindAt KRegs fresh_le)

def kB (ins : IIns) (pc : Nat) (ov : Option Bool) : Nat :=
  9 + costF (flds ins) + 7 * nextPc pc ov (some ins) + 7 * pc + 6

theorem encOut_len : forall ov : Option Bool, (encOut ov).length <= 1
  | none => Nat.zero_le 1
  | some _ => Nat.le_refl 1

theorem sum_arith (N1 N2 a1 a o C P : Nat) (h1 : N1 + 6 * a1 <= 9 * 1 + 6 * o) (h2 : N2 + 6 * a <= C + 6 * a1 + P) :
    N1 + N2 + 6 * a <= 9 + 6 * o + (C + P) := by
  have e1 : N1 + N2 + 6 * a + 6 * a1 = (N1 + 6 * a1) + (N2 + 6 * a) := by lib_nat
  have e2 : 9 + 6 * o + (C + P) + 6 * a1 = (9 * 1 + 6 * o) + (C + 6 * a1 + P) := by lib_nat
  exact Found.Pnp453.add_le_cancel _ _ _ (by rw [e1, e2]; exact Nat.add_le_add h1 h2)

theorem sum_arith2 (N1 N2 a1 a o C L P : Nat) (h1 : N1 + 6 * a1 <= 9 * 1 + 6 * o)
    (h2 : N2 + 6 * a <= C + 6 * a1 + L + P) : N1 + N2 + 6 * a <= 9 + 6 * o + (C + L + P) := by
  have e1 : N1 + N2 + 6 * a + 6 * a1 = (N1 + 6 * a1) + (N2 + 6 * a) := by lib_nat
  have e2 : 9 + 6 * o + (C + L + P) + 6 * a1 = (9 * 1 + 6 * o) + (C + 6 * a1 + L + P) := by lib_nat
  exact Found.Pnp453.add_le_cancel _ _ _ (by rw [e1, e2]; exact Nat.add_le_add h1 h2)

theorem kB_gen (ins : IIns) (pc : Nat) (ov : Option Bool) (N a o p : Nat) (hp : p = nextPc pc ov (some ins))
    (h : N + 6 * a <= 9 + 6 * o + costF (flds ins) + (7 * p + 4)) : N + 6 * a <= 6 * o + kB ins pc ov := by
  refine Nat.le_trans h (Nat.le.intro (k := 7 * pc + 2) ?_)
  rw [hp]
  show 9 + 6 * o + costF (flds ins) + (7 * nextPc pc ov (some ins) + 4) + (7 * pc + 2) =
    6 * o + (9 + costF (flds ins) + 7 * nextPc pc ov (some ins) + 7 * pc + 6)
  lib_nat

theorem kB_push (pc r : Nat) (b : Bool) (ov : Option Bool) (N a o L : Nat) (hL : L <= 1)
    (h : N + 6 * a <= 9 + 6 * o + (costF (flds (.base (.push r b))) + (L + 1) + (7 * pc + 4))) :
    N + 6 * a <= 6 * o + kB (.base (.push r b)) pc ov := by
  refine Nat.le_trans h ?_
  show 9 + 6 * o + (costF (flds (.base (.push r b))) + (L + 1) + (7 * pc + 4)) <=
    6 * o + (9 + costF (flds (.base (.push r b))) + 7 * nextPc pc ov (some (.base (.push r b))) + 7 * pc + 6)
  rw [next_push]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right hL 1) _) _) _) (Nat.le.intro (k := 7 * pc + 7) ?_)
  lib_nat

theorem nthN_le : forall (l : List Nat) (m : Nat), nthN l m <= lenF l
  | [], _ => Nat.zero_le _
  | a :: _, 0 => Nat.le_trans (Nat.le_add_right a 1) (Nat.le_add_right _ _)
  | _ :: l, m + 1 => Nat.le_trans (nthN_le l m) (Nat.le_add_left _ _)

theorem cs_bound (cs : Nat -> Nat) (l : List Nat) (hn : l.length <= 5)
    (hd : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs m) (cs m') = false) (x y : Nat -> List Bool)
    (c : forall m, m < l.length -> y (cs m) = trs (nthN l m))
    (k : forall m, m < 5 -> Fresh cs (cs m) l.length -> y (cs m) = x (cs m))
    (hz : forall m, m < 5 -> x (cs m) = []) : forall m, m < 5 -> (y (cs m)).length <= lenF l := by
  intro m hm
  cases Nat.lt_or_ge m l.length with
  | inl h => rw [c m h, Found.Pnp868.len_trs]; exact nthN_le l m
  | inr h =>
    rw [k m hm (fun m' hm' => hd m m' hm (Nat.lt_of_lt_of_le hm' hn) (Nat.lt_of_lt_of_le hm' h)), hz m hm]
    exact Nat.zero_le _

theorem inc_oneB (xs : List (List Bool)) (q : List IIns) (P i t : Nat) (h : IIncChain q P i t 1) (hit : Nat.beq i t = false)
    (x : Nat -> List Bool) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 * 1 + 6 * ones (x i) /\ IRuns xs q N P x (P + 7) y /\
      binV (y i) = binV (x i) + 1 /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N, y, b, R, yi, yt, yk⟩ := iinc_chainA xs q i t hit 1 P (x i) x h rfl ht
  exact ⟨N, y, b, R, yi, yt, yk⟩

/-- The generic case: one INC, then the field reads and the choice. -/
theorem gen_caseB (xs : List (List Bool)) (q : List IIns) (P k i t : Nat) (cs : Nat -> Nat)
    (ia ib ic O a Ex tm ga gb gc X : Nat) (l : List Nat) (rest pre : List Bool) (hn : l.length <= 5)
    (hI : IIncChain q P i t 1) (h : ExpAt q (P + 7) k i t cs l.length ia ib ic O Ex tm ga gb gc X)
    (R : KRegs i t cs O a Ex tm) (ha : ia < l.length) (hb : ib < l.length) (hc : ic < l.length)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (ov : Option Bool)
    (x : Nat -> List Bool) (hx : binV (x i) + 1 = pre.length) (ht : x t = [])
    (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (hE : x Ex = []) (hm : x tm = []) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y i) <= 9 + 6 * ones (x i) + costF l + (7 * pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov + 4) /\
      (forall m, m < 5 -> (y (cs m)).length <= lenF l) /\
      IRuns xs q N P x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      y Ex = trs (pick3 (nthN l ia) (nthN l ib) (nthN l ic) ov) /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := inc_oneB xs q P i t hI R.it x ht
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r := k1
  obtain ⟨N2, y, b2, R2, i2, t2, c2, yE, yO, ym, yk⟩ := Found.Pnp1052.exp_runB xs q (P + 7) k i t cs ia ib ic O Ex tm ga gb gc X l rest pre h R.it
    (fresh_le cs i _ R.fi hn) (fresh_le cs t _ R.ft hn)
    (fun m m' hm hm' hl => R.hd m m' (Nat.lt_of_lt_of_le hm hn) (Nat.lt_of_lt_of_le hm' hn) hl)
    (fresh_le cs O _ R.fO hn) (fresh_le cs Ex _ R.fE hn) (fresh_le cs tm _ R.fm hn)
    R.Oi R.Ot R.Ei R.Et R.mi R.mt R.OE R.Om R.Em ha hb hc hk ov y1 (by rw [i1]; exact hx) t1
    (fun m hm => by
      rw [kk (cs m) (beq_symm _ _ (R.fi m (Nat.lt_of_lt_of_le hm hn))) (beq_symm _ _ (R.ft m (Nat.lt_of_lt_of_le hm hn)))]
      exact hz m (Nat.lt_of_lt_of_le hm hn))
    (by rw [kk O R.Oi R.Ot]; exact hO) (by rw [kk Ex R.Ei R.Et]; exact hE) (by rw [kk tm R.mi R.mt]; exact hm)
  have cb : forall m, m < 5 -> (y (cs m)).length <= lenF l := cs_bound cs l hn R.hd y1 y c2
    (fun m hm f => yk (cs m) (beq_symm _ _ (R.fi m hm)) (beq_symm _ _ (R.ft m hm)) f (beq_symm _ _ (R.fO m hm))
      (beq_symm _ _ (R.fE m hm)) (beq_symm _ _ (R.fm m hm)))
    (fun m hm => by rw [kk (cs m) (beq_symm _ _ (R.fi m hm)) (beq_symm _ _ (R.ft m hm))]; exact hz m hm)
  refine ⟨N1 + N2, y, Nat.le_trans (sum_arith _ _ _ _ _ _ _ b1 b2) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm), cb, iruns_seq xs q _ _ P (P + 7) X x y1 y R1 R2, i2, t2, yE, yO, ym, ?_⟩
  intro r ri rt rf rO rE rm
  rw [yk r ri rt (fresh_le cs r _ rf hn) rO rE rm]
  exact kk r ri rt

/-- The push case: one INC, the field read, the emptying of O and pc + 1. -/
theorem push_caseB (xs : List (List Bool)) (q : List IIns) (P k i t : Nat) (cs : Nat -> Nat)
    (O a Ex tm P1 X : Nat) (l : List Nat) (rest pre : List Bool) (hn : l.length <= 5)
    (hI : IIncChain q P i t 1) (h : ExpPushAt q (P + 7) k i t cs l.length O a Ex tm P1 X)
    (R : KRegs i t cs O a Ex tm) (hk : nthS xs k = some (pre ++ unAs l rest)) (pc : Nat)
    (x : Nat -> List Bool) (hx : binV (x i) + 1 = pre.length) (ht : x t = [])
    (hz : forall m, m < 5 -> x (cs m) = []) (ha : x a = trs pc) (hE : x Ex = []) (hm : x tm = []) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y i) <= 9 + 6 * ones (x i) + (costF l + ((x O).length + 1) + (7 * pc + 4)) /\
      (forall m, m < 5 -> (y (cs m)).length <= lenF l) /\
      IRuns xs q N P x X y /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      y Ex = trs (pc + 1) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := inc_oneB xs q P i t hI R.it x ht
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r := k1
  obtain ⟨N2, y, b2, R2, i2, t2, c2, yE, ya, yO, ym, yk⟩ := Found.Pnp1054.exp_push_runB xs q (P + 7) k i t cs O a Ex tm P1 X l rest pre h R.it
    (fresh_le cs i _ R.fi hn) (fresh_le cs t _ R.ft hn)
    (fun m m' hm hm' hl => R.hd m m' (Nat.lt_of_lt_of_le hm hn) (Nat.lt_of_lt_of_le hm' hn) hl)
    (fresh_le cs O _ R.fO hn) (fresh_le cs a _ R.fa hn) (fresh_le cs Ex _ R.fE hn) (fresh_le cs tm _ R.fm hn)
    R.Oi R.Ot R.ai R.aT R.Ei R.Et R.mi R.mt R.Oa R.OE R.Om R.aE R.am R.Em hk pc y1 (by rw [i1]; exact hx) t1
    (fun m hm => by
      rw [kk (cs m) (beq_symm _ _ (R.fi m (Nat.lt_of_lt_of_le hm hn))) (beq_symm _ _ (R.ft m (Nat.lt_of_lt_of_le hm hn)))]
      exact hz m (Nat.lt_of_lt_of_le hm hn))
    (by rw [kk a R.ai R.aT]; exact ha) (by rw [kk Ex R.Ei R.Et]; exact hE) (by rw [kk tm R.mi R.mt]; exact hm)
  rw [kk O R.Oi R.Ot] at b2
  have cb : forall m, m < 5 -> (y (cs m)).length <= lenF l := cs_bound cs l hn R.hd y1 y c2
    (fun m hm f => yk (cs m) (beq_symm _ _ (R.fi m hm)) (beq_symm _ _ (R.ft m hm)) f (beq_symm _ _ (R.fO m hm))
      (beq_symm _ _ (R.fa m hm)) (beq_symm _ _ (R.fE m hm)) (beq_symm _ _ (R.fm m hm)))
    (fun m hm => by rw [kk (cs m) (beq_symm _ _ (R.fi m hm)) (beq_symm _ _ (R.ft m hm))]; exact hz m hm)
  refine ⟨N1 + N2, y, sum_arith2 _ _ _ _ _ _ _ _ b1 b2, cb, iruns_seq xs q _ _ P (P + 7) X x y1 y R1 R2, i2, t2, yE, ya, yO, ym, ?_⟩
  intro r ri rt rf rO ra rE rm
  rw [yk r ri rt (fresh_le cs r _ rf hn) rO ra rE rm]
  exact kk r ri rt

theorem kind_runB (xs : List (List Bool)) (q : List IIns) (k i t : Nat) (cs : Nat -> Nat)
    (O a Ex tm Pp Pj Pr PdF PdT X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T : Nat)
    (h : KindAt q k i t cs O a Ex tm Pp Pj Pr PdF PdT X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T)
    (R : KRegs i t cs O a Ex tm) (ins : IIns) (cd rest : List Bool)
    (hk : nthS xs k = some ((cd ++ true :: hdrB ins) ++ unAs (flds ins) rest)) (ov : Option Bool) (pc : Nat)
    (x : Nat -> List Bool) (hx : binV (x i) = cd.length + (hdrB ins).length) (ht : x t = [])
    (hz : forall m, m < 5 -> x (cs m) = []) (hO : x O = encOut ov) (ha : x a = trs pc) (hE : x Ex = [])
    (hm : x tm = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 6 * ones (x i) + kB ins pc ov /\
      (forall m, m < 5 -> (y (cs m)).length <= lenF (flds ins)) /\
      IRuns xs q N (tagX Pp Pj Pr PdF PdT ins) x X y /\
      binV (y i) = cd.length + (hdrB ins).length + 1 + lenF (flds ins) /\ y t = [] /\
      y Ex = trs (nextPc pc ov (some ins)) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
  have hl : (cd ++ true :: hdrB ins).length = cd.length + (hdrB ins).length + 1 := Found.Pnp763.len_app' _ _
  have hx1 : binV (x i) + 1 = (cd ++ true :: hdrB ins).length := by rw [hl, hx]
  have finish : forall (N : Nat) (y : Nat -> List Bool) (P : Nat) (v : Nat), P = tagX Pp Pj Pr PdF PdT ins ->
      N + 6 * ones (y i) <= 6 * ones (x i) + kB ins pc ov ->
      (forall m, m < 5 -> (y (cs m)).length <= lenF (flds ins)) -> IRuns xs q N P x X y -> binV (y i) = (cd ++ true :: hdrB ins).length + lenF (flds ins) -> y t = [] ->
      y Ex = trs v -> v = nextPc pc ov (some ins) -> y a = trs pc -> y O = [] -> y tm = [] ->
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
        Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r) ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= 6 * ones (x i) + kB ins pc ov /\
        (forall m, m < 5 -> (y (cs m)).length <= lenF (flds ins)) /\
        IRuns xs q N (tagX Pp Pj Pr PdF PdT ins) x X y /\
        binV (y i) = cd.length + (hdrB ins).length + 1 + lenF (flds ins) /\ y t = [] /\
        y Ex = trs (nextPc pc ov (some ins)) /\ y a = trs pc /\ y O = [] /\ y tm = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r O = false ->
          Nat.beq r a = false -> Nat.beq r Ex = false -> Nat.beq r tm = false -> y r = x r := by
    intro N y P v hP bN cb RR yi yt yE hv ya yO ym yk
    rw [hP] at RR
    rw [hl] at yi
    rw [hv] at yE
    exact ⟨N, y, bN, cb, RR, yi, yt, yE, ya, yO, ym, yk⟩
  have gen := fun (P ia ib ic ga gb gc : Nat) (hn : (flds ins).length <= 5) (hI : IIncChain q P i t 1)
      (hE' : ExpAt q (P + 7) k i t cs (flds ins).length ia ib ic O Ex tm ga gb gc X)
      (h1 : ia < (flds ins).length) (h2 : ib < (flds ins).length) (h3 : ic < (flds ins).length) =>
    gen_caseB xs q P k i t cs ia ib ic O a Ex tm ga gb gc X (flds ins) rest _ hn hI hE' R h1 h2 h3 hk ov x hx1 ht hz hO hE hm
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
        obtain ⟨N, y, bN, cb, RR, yi, yt, yE, ya, yO, ym, yk⟩ := push_caseB xs q PdF k i t cs O a Ex tm P1F X [r] rest _
          (Nat.le_of_ble_eq_true rfl) h.iF h.eF R hk pc x hx1 ht hz ha hE hm
        exact finish N y PdF (pc + 1) rfl (kB_push pc r false ov _ _ _ _ (by rw [hO]; exact encOut_len ov) bN) cb RR yi yt yE (next_push pc r false ov).symm ya yO ym yk
      | true =>
        obtain ⟨N, y, bN, cb, RR, yi, yt, yE, ya, yO, ym, yk⟩ := push_caseB xs q PdT k i t cs O a Ex tm P1T X [r] rest _
          (Nat.le_of_ble_eq_true rfl) h.iT h.eT R hk pc x hx1 ht hz ha hE hm
        exact finish N y PdT (pc + 1) rfl (kB_push pc r true ov _ _ _ _ (by rw [hO]; exact encOut_len ov) bN) cb RR yi yt yE (next_push pc r true ov).symm ya yO ym yk
    | pop r e z w =>
      obtain ⟨N, y, bN, cb, RR, yi, yt, yE, yO, ym, yk⟩ := gen Pp 1 2 3 gaP gbP gcP (Nat.le_of_ble_eq_true rfl) h.iP h.eP
        (lt 1 4 rfl) (lt 2 4 rfl) (lt 3 4 rfl)
      exact finish N y Pp _ rfl (kB_gen _ _ _ _ _ _ _ (next_pop pc r e z w ov) bN) cb RR yi yt yE (next_pop pc r e z w ov).symm (keepA y yk) yO ym
        (fun r ri rt rf rO _ rE rm => yk r ri rt rf rO rE rm)
    | jmp l0 =>
      obtain ⟨N, y, bN, cb, RR, yi, yt, yE, yO, ym, yk⟩ := gen Pj 0 0 0 gaJ gbJ gcJ (Nat.le_of_ble_eq_true rfl) h.iJ h.eJ
        (lt 0 1 rfl) (lt 0 1 rfl) (lt 0 1 rfl)
      exact finish N y Pj _ rfl (kB_gen _ _ _ _ _ _ _ (by rw [pick3_same, next_jmp]) bN) cb RR yi yt yE (by rw [pick3_same, next_jmp]) (keepA y yk) yO ym
        (fun r ri rt rf rO _ rE rm => yk r ri rt rf rO rE rm)
  | rdx kk ii e z w =>
    obtain ⟨N, y, bN, cb, RR, yi, yt, yE, yO, ym, yk⟩ := gen Pr 2 3 4 gaR gbR gcR (Nat.le_refl 5) h.iR h.eR
      (lt 2 5 rfl) (lt 3 5 rfl) (lt 4 5 rfl)
    exact finish N y Pr _ rfl (kB_gen _ _ _ _ _ _ _ (next_rdx pc kk ii e z w ov) bN) cb RR yi yt yE (next_rdx pc kk ii e z w ov).symm (keepA y yk) yO ym
      (fun r ri rt rf rO _ rE rm => yk r ri rt rf rO rE rm)

end Found.Pnp1055

#print axioms Found.Pnp1055.encOut_len
#print axioms Found.Pnp1055.sum_arith
#print axioms Found.Pnp1055.sum_arith2
#print axioms Found.Pnp1055.kB_gen
#print axioms Found.Pnp1055.kB_push
#print axioms Found.Pnp1055.nthN_le
#print axioms Found.Pnp1055.cs_bound
#print axioms Found.Pnp1055.inc_oneB
#print axioms Found.Pnp1055.gen_caseB
#print axioms Found.Pnp1055.push_caseB
#print axioms Found.Pnp1055.kind_runB
