/-
  T330 piece 922. found/Pnp922 -- the kind dispatch of the register pass (route (a)-2, route R1:
  at the five exits of the kind branch (Pnp876) one INC steps past the header and the case of
  Pnp918, Pnp919 or Pnp921 runs; a jump has no effect).

  EffKindAt places the cases at the exits. resX gives the exit reached: ok for a push or a jump,
  for a pop of e the pop check exit chkL when e = d0 and ok otherwise, for a read with index e the
  read check exit chkV (on string dsel ku0 ku1 ku2 kuN kf, kf the string number of the read, Pnp1107) when e = d0 and ok otherwise. From the exit of the kind of
  ins, with the position on the last header bit, the run reaches resX with
  S = effStep d0 s (effOf (some ins)), R kept and every register outside the work registers kept
  (effkind_run).
    * EffKindAt, resX, KeepW; fresh_dn, effkind_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp921
import found.Pnp1107
import found.Pnp877
import found.Pnp913

namespace Found.Pnp922

open Found.Pnp1103 (dsel)
open Found.Pnp20 (selR)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp786 (tl)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp825 (effStep effOf)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs)
open Found.Pnp844 (hdrB flds)
open Found.Pnp849 (Fresh nthN)
open Found.Pnp859 (tagX)
open Found.Pnp864 (encOut)
open Found.Pnp895 (chkL)
open Found.Pnp897 (chkV)
open Found.Pnp918 (PushStepAt pushstep_run)
open Found.Pnp919 (PopStepAt PR popstep_yes popstep_no)
open Found.Pnp921 (PR5)

structure EffKindAt (q : List IIns) (k i t : Nat) (cs : Nat -> Nat) (R tmp tm s1 s2 S O Pp Pj Pr PdF PdT ok bad : Nat)
    (yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat) : Prop where
  iF : IIncChain q PdF i t 1
  sF : PushStepAt q (PdF + 7) k i t (cs 0) R tmp tm s1 s2 yF nF S ok false
  iT : IIncChain q PdT i t 1
  sT : PushStepAt q (PdT + 7) k i t (cs 0) R tmp tm s1 s2 yT nT S ok true
  iP : IIncChain q Pp i t 1
  sP : PopStepAt q (Pp + 7) k i t cs R tmp tm s1 s2 yP nP S O eP zP wP ok bad
  jJ : inthI q Pj = some (.base (.jmp ok))
  iR : IIncChain q Pr i t 1
  sR : Found.Pnp1107.RdStep3At q (Pr + 7) k i t cs R tmp tm s1 s2 yR nR S O ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N ok bad

def resX (xs : List (List Bool)) (ku0 ku1 ku2 kuN ok bad : Nat) (ov : Option Bool) (s : List Bool) (d0 : Nat) : IIns -> Nat
  | .base (.push _ _) => ok
  | .base (.pop e _ _ _) => match Nat.beq e d0 with
    | true => chkL ok bad ov s
    | false => ok
  | .base (.jmp _) => ok
  | .rdx kf e _ _ _ => match Nat.beq e d0 with
    | true => chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s))
    | false => ok

/-- r is none of the work registers of the pass step. -/
def KeepW (i t : Nat) (cs : Nat -> Nat) (tmp tm s1 s2 S O r : Nat) : Prop :=
  Nat.beq r i = false /\ Nat.beq r t = false /\ Fresh cs r 5 /\ Nat.beq r tmp = false /\ Nat.beq r tm = false /\
    Nat.beq r s1 = false /\ Nat.beq r s2 = false /\ Nat.beq r S = false /\ Nat.beq r O = false

theorem fresh_dn (cs : Nat -> Nat) (r n : Nat) (h : Fresh cs r 5) (hn : n <= 5) : Fresh cs r n :=
  fun m hm => h m (Nat.lt_of_lt_of_le hm hn)

theorem effkind_run (xs : List (List Bool)) (q : List IIns) (k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 S O Pp Pj Pr PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
    (h : EffKindAt q k i t cs R tmp tm s1 s2 S O Pp Pj Pr PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
    (P : PR i t cs R tmp tm s1 s2 S O) (P5 : PR5 i t cs R tmp tm s1 s2 S O) (ins : IIns) (cd rest s : List Bool)
    (ov : Option Bool) (d0 : Nat)
    (hk : nthS xs k = some ((cd ++ true :: hdrB ins) ++ unAs (flds ins) rest)) (x : Nat -> List Bool)
    (hx : binV (x i) = cd.length + (hdrB ins).length) (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = [])
    (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = []) (hS : x S = s) (hO : x O = encOut ov) :
    Exists fun N => Exists fun y => IRuns xs q N (tagX Pp Pj Pr PdF PdT ins) x (resX xs ku0 ku1 ku2 kuN ok bad ov s d0 ins) y /\
      y S = effStep d0 s (effOf (some ins)) /\ y R = trs d0 /\
      forall r, KeepW i t cs tmp tm s1 s2 S O r -> Nat.beq r R = false -> y r = x r := by
  have hl : (cd ++ true :: hdrB ins).length = binV (x i) + 1 := by
    rw [Found.Pnp763.len_app', hx]; rfl
  have inc := fun (P0 : Nat) (hI : IIncChain q P0 i t 1) => Found.Pnp877.inc_one xs q P0 i t hI P.it x ht
  have kk : forall (y1 : Nat -> List Bool), (forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r) ->
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r := fun _ h => h
  have hpre : forall (y1 : Nat -> List Bool), binV (y1 i) = binV (x i) + 1 ->
      binV (y1 i) = (cd ++ true :: hdrB ins).length := fun y1 h1 => by rw [h1, hl]
  -- registers named by the step, read after the INC
  have tr := fun (y1 : Nat -> List Bool) (k1 : forall r, Nat.beq r i = false -> Nat.beq r t = false -> y1 r = x r)
      (r : Nat) (ri : Nat.beq r i = false) (rt : Nat.beq r t = false) => k1 r ri rt
  cases ins with
  | base bb =>
    cases bb with
    | push r b =>
      cases b with
      | false =>
        obtain ⟨N1, y1, R1, i1, t1, k1⟩ := inc PdF h.iF
        obtain ⟨N2, y, R2, yS, yR, _, _, _, _, _, _, _, yk⟩ := pushstep_run xs q (PdF + 7) k i t (cs 0) R tmp tm s1 s2
          yF nF S ok false h.sF P.D P.E P.I r d0 _ rest s hk y1 (hpre y1 i1) t1
          (by rw [k1 (cs 0) (beq_symm _ _ (P.fi 0 (Nat.succ_pos 3))) (beq_symm _ _ (P.ft 0 (Nat.succ_pos 3)))];
              exact hz 0 (Nat.succ_pos 4))
          (by rw [tr y1 k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)]; exact hR)
          (by rw [tr y1 k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)]; exact htp)
          (by rw [tr y1 k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')]; exact hm)
          (by rw [tr y1 k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)]; exact hS)
        refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 PdF (PdF + 7) ok x y1 y R1 R2, ?_, yR, ?_⟩
        · rw [yS]; exact Found.Pnp913.push_match r d0 false s
        · intro r' W rR
          obtain ⟨ri, rt, rf, rtp, rm, r1, r2, rS, _⟩ := W
          rw [yk r' ri rt (rf 0 (Nat.succ_pos 4)) rR rtp rm r1 r2 rS]
          exact k1 r' ri rt
      | true =>
        obtain ⟨N1, y1, R1, i1, t1, k1⟩ := inc PdT h.iT
        obtain ⟨N2, y, R2, yS, yR, _, _, _, _, _, _, _, yk⟩ := pushstep_run xs q (PdT + 7) k i t (cs 0) R tmp tm s1 s2
          yT nT S ok true h.sT P.D P.E P.I r d0 _ rest s hk y1 (hpre y1 i1) t1
          (by rw [k1 (cs 0) (beq_symm _ _ (P.fi 0 (Nat.succ_pos 3))) (beq_symm _ _ (P.ft 0 (Nat.succ_pos 3)))];
              exact hz 0 (Nat.succ_pos 4))
          (by rw [tr y1 k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)]; exact hR)
          (by rw [tr y1 k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)]; exact htp)
          (by rw [tr y1 k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')]; exact hm)
          (by rw [tr y1 k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)]; exact hS)
        refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 PdT (PdT + 7) ok x y1 y R1 R2, ?_, yR, ?_⟩
        · rw [yS]; exact Found.Pnp913.push_match r d0 true s
        · intro r' W rR
          obtain ⟨ri, rt, rf, rtp, rm, r1, r2, rS, _⟩ := W
          rw [yk r' ri rt (rf 0 (Nat.succ_pos 4)) rR rtp rm r1 r2 rS]
          exact k1 r' ri rt
    | pop e a1 a2 a3 =>
      obtain ⟨N1, y1, R1, i1, t1, k1⟩ := inc Pp h.iP
      have z4 : forall m, m < 4 -> y1 (cs m) = [] := fun m hm => by
        rw [k1 (cs m) (beq_symm _ _ (P.fi m hm)) (beq_symm _ _ (P.ft m hm))]
        exact hz m (Nat.lt_succ_of_lt hm)
      have yR0 : y1 R = trs d0 := by rw [tr y1 k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)]; exact hR
      have ytp : y1 tmp = [] := by rw [tr y1 k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)]; exact htp
      have ytm : y1 tm = [] := by rw [tr y1 k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')]; exact hm
      have yS0 : y1 S = s := by rw [tr y1 k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)]; exact hS
      have yO0 : y1 O = encOut ov := by rw [tr y1 k1 O (beq_symm _ _ P.iO) (beq_symm _ _ P.tO)]; exact hO
      cases eb : Nat.beq e d0 with
      | true =>
        have ed : e = d0 := Nat.eq_of_beq_eq_true eb
        have hk' := hk
        rw [ed] at hk'
        obtain ⟨N2, y, R2, yS, _, yR, _, _, _, yk⟩ := popstep_yes xs q (Pp + 7) k i t cs R tmp tm s1 s2 yP nP S O eP zP wP ok bad
          h.sP P d0 a1 a2 a3 _ rest s ov hk' y1 (hpre y1 i1) t1 z4 yR0 ytp ytm yS0 yO0
        refine ⟨N1 + N2, y, ?_, ?_, yR, ?_⟩
        · show IRuns xs q _ Pp x (match Nat.beq e d0 with
            | true => chkL ok bad ov s
            | false => ok) y
          rw [eb]; exact iruns_seq xs q N1 N2 Pp (Pp + 7) _ x y1 y R1 R2
        · rw [yS, ed]; exact (Found.Pnp913.pop_eq xs (fun _ => ⟨0, none⟩) (fun _ => .pop d0) d0 0 s rfl).1.symm
        · intro r' W rR
          obtain ⟨ri, rt, rf, rtp, rm, r1, r2, rS, rO⟩ := W
          rw [yk r' ri rt (fresh_dn cs r' 4 rf (Nat.le_succ 4)) rR rtp rm r1 r2 rS rO]
          exact k1 r' ri rt
      | false =>
        have ne : e = d0 -> False := fun he => by rw [he, Found.Pnp10.beq_refl] at eb; cases eb
        obtain ⟨N2, y, R2, yS, yR, _, _, _, yk⟩ := popstep_no xs q (Pp + 7) k i t cs R tmp tm s1 s2 yP nP S O eP zP wP ok bad
          h.sP P e d0 a1 a2 a3 ne _ rest s hk y1 (hpre y1 i1) t1 z4 yR0 ytp ytm yS0
        refine ⟨N1 + N2, y, ?_, ?_, yR, ?_⟩
        · show IRuns xs q _ Pp x (match Nat.beq e d0 with
            | true => chkL ok bad ov s
            | false => ok) y
          rw [eb]; exact iruns_seq xs q N1 N2 Pp (Pp + 7) _ x y1 y R1 R2
        · rw [yS]
          show s = selR (Nat.beq d0 e) (tl s) s
          rw [Found.Pnp913.beq_comm', eb]; rfl
        · intro r' W rR
          obtain ⟨ri, rt, rf, rtp, rm, r1, r2, _, _⟩ := W
          rw [yk r' ri rt (fresh_dn cs r' 4 rf (Nat.le_succ 4)) rR rtp rm r1 r2]
          exact k1 r' ri rt
    | jmp l0 =>
      exact ⟨1, x, irun1_jmp xs q Pj ok h.jJ x, by rw [hS]; rfl, hR, fun _ _ _ => rfl⟩
  | rdx kf e a2 a3 a4 =>
    obtain ⟨N1, y1, R1, i1, t1, k1⟩ := inc Pr h.iR
    have z5 : forall m, m < 5 -> y1 (cs m) = [] := fun m hm => by
      rw [k1 (cs m) (beq_symm _ _ (P5.fi m hm)) (beq_symm _ _ (P5.ft m hm))]
      exact hz m hm
    have yR0 : y1 R = trs d0 := by rw [tr y1 k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)]; exact hR
    have ytp : y1 tmp = [] := by rw [tr y1 k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)]; exact htp
    have ytm : y1 tm = [] := by rw [tr y1 k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')]; exact hm
    have yS0 : y1 S = s := by rw [tr y1 k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)]; exact hS
    have yO0 : y1 O = encOut ov := by rw [tr y1 k1 O (beq_symm _ _ P.iO) (beq_symm _ _ P.tO)]; exact hO
    cases eb : Nat.beq e d0 with
    | true =>
      have ed : e = d0 := Nat.eq_of_beq_eq_true eb
      obtain ⟨N2, y, _, R2, yS, _, yR, _, _, _, yk⟩ := Found.Pnp1107.rdstep3_yesB xs q (Pr + 7) k i t cs R tmp tm s1 s2 yR nR S O ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N ok bad
        h.sR P5 [kf, e, a2, a3, a4] rfl d0 ed _ rest s ov hk y1 (hpre y1 i1) t1 z5 yR0 ytp ytm yS0 yO0
        (d0 + ((y1 s1).length + (y1 s2).length)) (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
      refine ⟨N1 + N2, y, ?_, by rw [yS]; rfl, yR, ?_⟩
      · show IRuns xs q _ Pr x (match Nat.beq e d0 with
          | true => chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s))
          | false => ok) y
        rw [eb]; exact iruns_seq xs q N1 N2 Pr (Pr + 7) _ x y1 y R1 R2
      · intro r' W rR
        obtain ⟨ri, rt, rf, rtp, rm, r1, r2, _, rO⟩ := W
        rw [yk r' ri rt rf rR rtp rm r1 r2 rO]
        exact k1 r' ri rt
    | false =>
      have ne : e = d0 -> False := fun he => by rw [he, Found.Pnp10.beq_refl] at eb; cases eb
      obtain ⟨N2, y, _, R2, yS, yR, _, _, _, yk⟩ := Found.Pnp1107.rdstep3_noB xs q (Pr + 7) k i t cs R tmp tm s1 s2 yR nR S O ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N ok bad
        h.sR P5 [kf, e, a2, a3, a4] rfl d0 ne _ rest s hk y1 (hpre y1 i1) t1 z5 yR0 ytp ytm yS0
        (e + ((y1 s1).length + (y1 s2).length)) (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
      refine ⟨N1 + N2, y, ?_, by rw [yS]; rfl, yR, ?_⟩
      · show IRuns xs q _ Pr x (match Nat.beq e d0 with
          | true => chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s))
          | false => ok) y
        rw [eb]; exact iruns_seq xs q N1 N2 Pr (Pr + 7) _ x y1 y R1 R2
      · intro r' W rR
        obtain ⟨ri, rt, rf, rtp, rm, r1, r2, _, _⟩ := W
        rw [yk r' ri rt rf rR rtp rm r1 r2]
        exact k1 r' ri rt

end Found.Pnp922

#print axioms Found.Pnp922.fresh_dn
#print axioms Found.Pnp922.effkind_run
