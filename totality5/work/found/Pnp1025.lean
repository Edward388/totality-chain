/-
  T330 piece 1025. found/Pnp1025 -- the kind dispatch within a step bound (route (a)-2, route R1,
  the time count (viii): at each exit of the kind branch one INC (at most 9 + 6 ones of the
  position register, Pnp819) and the push, pop or read step (Pnp1021, Pnp1022, Pnp1024) run; a jump
  takes one step; so the dispatch of Pnp922 takes at most
  9 + 6 ones (x i) + costF (flds ins) + cRE S0 S0 d0 + 5 steps when the register field of ins
  and the spare registers are at most S0).

  eF: the register field of an instruction. inc_oneB: one INC with its cost. cRE_mono: the test
  bound grows with the field. fin, fin5, one_le: the sums. effkind_runB: effkind_run with the bound.
    * eF; inc_oneB, cRE_mono, e7, fin, fin5, one_le, effkind_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp922
import found.Pnp1107
import found.Pnp1024

namespace Found.Pnp1025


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
open Found.Pnp921 (RdStepAt PR5 rdstep_yes rdstep_no)

open Found.Pnp819 (ones)
open Found.Pnp843 (costF)
open Found.Pnp922 (EffKindAt resX KeepW fresh_dn)
open Found.Pnp1018 (cRE)

def eF : IIns -> Nat
  | .base (.push r _) => r
  | .base (.pop e _ _ _) => e
  | .base (.jmp _) => 0
  | .rdx _ e _ _ _ => e

theorem inc_oneB (xs : List (List Bool)) (q : List IIns) (P i t : Nat) (h : IIncChain q P i t 1) (hit : Nat.beq i t = false)
    (x : Nat -> List Bool) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 9 + 6 * ones (x i) /\ IRuns xs q N P x (P + 7) y /\
      binV (y i) = binV (x i) + 1 /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N, y, b, R, yi, yt, yk⟩ := Found.Pnp819.iinc_chainA xs q i t hit 1 P (x i) x h rfl ht
  exact ⟨N, y, b, R, yi, yt, yk⟩

theorem cRE_mono (S0 e e' d : Nat) (h : e <= e') : cRE S0 e d <= cRE S0 e' d := by
  have a : 5 * (e + d) + 3 <= 5 * (e' + d) + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.add_le_add_right h d)) 3
  exact Nat.add_le_add (Nat.add_le_add_left a _)
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left a _) S0) 1))

theorem e7 (N1 c A B : Nat) : N1 + (c + A + B) = N1 + A + c + B := by lib_nat

theorem fin (N1 N2 o o' c c' r r' : Nat) (h1 : N1 + 6 * o' <= 9 + 6 * o) (h2 : N2 <= c + 6 * o' + (r + 2))
    (hc : c <= c') (hr : r <= r') : N1 + N2 <= 9 + 6 * o + c' + (r' + 5) := by
  refine Nat.le_trans (Nat.add_le_add_left h2 N1) ?_
  rw [e7]
  exact Nat.add_le_add (Nat.add_le_add h1 hc) (Nat.add_le_add hr (Nat.le_of_ble_eq_true rfl))

theorem fin5 (N1 N2 o o' c c' r r' : Nat) (h1 : N1 + 6 * o' <= 9 + 6 * o) (h2 : N2 <= c + 6 * o' + (r + 5))
    (hc : c <= c') (hr : r <= r') : N1 + N2 <= 9 + 6 * o + c' + (r' + 5) := by
  refine Nat.le_trans (Nat.add_le_add_left h2 N1) ?_
  rw [e7]
  exact Nat.add_le_add (Nat.add_le_add h1 hc) (Nat.add_le_add_right hr 5)

theorem one_le (a b c : Nat) : 1 <= 9 + a + b + c :=
  Nat.le_trans (Nat.le_add_right 1 8) (Nat.le_trans (Nat.le_add_right 9 a)
    (Nat.le_trans (Nat.le_add_right _ b) (Nat.le_add_right _ c)))

theorem effkind_runB (xs : List (List Bool)) (q : List IIns) (k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 S O Pp Pj Pr PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N : Nat)
    (h : EffKindAt q k i t cs R tmp tm s1 s2 S O Pp Pj Pr PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N)
    (P : PR i t cs R tmp tm s1 s2 S O) (P5 : PR5 i t cs R tmp tm s1 s2 S O) (ins : IIns) (cd rest s : List Bool)
    (ov : Option Bool) (d0 : Nat)
    (hk : nthS xs k = some ((cd ++ true :: hdrB ins) ++ unAs (flds ins) rest)) (x : Nat -> List Bool)
    (hx : binV (x i) = cd.length + (hdrB ins).length) (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = [])
    (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = []) (hS : x S = s) (hO : x O = encOut ov) (S0 : Nat)
    (he : eF ins <= S0) (h1' : (x s1).length <= S0) (h2' : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= 9 + 6 * ones (x i) + costF (flds ins) + (cRE S0 S0 d0 + 5) /\ IRuns xs q N (tagX Pp Pj Pr PdF PdT ins) x (resX xs ku0 ku1 ku2 kuN ok bad ov s d0 ins) y /\
      y S = effStep d0 s (effOf (some ins)) /\ y R = trs d0 /\
      forall r, KeepW i t cs tmp tm s1 s2 S O r -> Nat.beq r R = false -> y r = x r := by
  have hl : (cd ++ true :: hdrB ins).length = binV (x i) + 1 := by
    rw [Found.Pnp763.len_app', hx]; rfl
  have inc := fun (P0 : Nat) (hI : IIncChain q P0 i t 1) => inc_oneB xs q P0 i t hI P.it x ht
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
        obtain ⟨N1, y1, bN1, R1, i1, t1, k1⟩ := inc PdF h.iF
        obtain ⟨N2, y, bN2, R2, yS, yR, _, _, _, _, _, _, _, yk⟩ := Found.Pnp1021.pushstep_runB xs q (PdF + 7) k i t (cs 0) R tmp tm s1 s2
          yF nF S ok false h.sF P.D P.E P.I r d0 _ rest s hk y1 (hpre y1 i1) t1
          (by rw [k1 (cs 0) (beq_symm _ _ (P.fi 0 (Nat.succ_pos 3))) (beq_symm _ _ (P.ft 0 (Nat.succ_pos 3)))];
              exact hz 0 (Nat.succ_pos 4))
          (by rw [tr y1 k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)]; exact hR)
          (by rw [tr y1 k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)]; exact htp)
          (by rw [tr y1 k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')]; exact hm)
          (by rw [tr y1 k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)]; exact hS) S0 he
          (by rw [tr y1 k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)]; exact h1')
          (by rw [tr y1 k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)]; exact h2')
        refine ⟨N1 + N2, y, fin _ _ _ _ _ _ _ _ bN1 bN2 (Nat.le_refl _) (cRE_mono S0 _ _ d0 he), iruns_seq xs q N1 N2 PdF (PdF + 7) ok x y1 y R1 R2, ?_, yR, ?_⟩
        · rw [yS]; exact Found.Pnp913.push_match r d0 false s
        · intro r' W rR
          obtain ⟨ri, rt, rf, rtp, rm, r1, r2, rS, _⟩ := W
          rw [yk r' ri rt (rf 0 (Nat.succ_pos 4)) rR rtp rm r1 r2 rS]
          exact k1 r' ri rt
      | true =>
        obtain ⟨N1, y1, bN1, R1, i1, t1, k1⟩ := inc PdT h.iT
        obtain ⟨N2, y, bN2, R2, yS, yR, _, _, _, _, _, _, _, yk⟩ := Found.Pnp1021.pushstep_runB xs q (PdT + 7) k i t (cs 0) R tmp tm s1 s2
          yT nT S ok true h.sT P.D P.E P.I r d0 _ rest s hk y1 (hpre y1 i1) t1
          (by rw [k1 (cs 0) (beq_symm _ _ (P.fi 0 (Nat.succ_pos 3))) (beq_symm _ _ (P.ft 0 (Nat.succ_pos 3)))];
              exact hz 0 (Nat.succ_pos 4))
          (by rw [tr y1 k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)]; exact hR)
          (by rw [tr y1 k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)]; exact htp)
          (by rw [tr y1 k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')]; exact hm)
          (by rw [tr y1 k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)]; exact hS) S0 he
          (by rw [tr y1 k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)]; exact h1')
          (by rw [tr y1 k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)]; exact h2')
        refine ⟨N1 + N2, y, fin _ _ _ _ _ _ _ _ bN1 bN2 (Nat.le_refl _) (cRE_mono S0 _ _ d0 he), iruns_seq xs q N1 N2 PdT (PdT + 7) ok x y1 y R1 R2, ?_, yR, ?_⟩
        · rw [yS]; exact Found.Pnp913.push_match r d0 true s
        · intro r' W rR
          obtain ⟨ri, rt, rf, rtp, rm, r1, r2, rS, _⟩ := W
          rw [yk r' ri rt (rf 0 (Nat.succ_pos 4)) rR rtp rm r1 r2 rS]
          exact k1 r' ri rt
    | pop e a1 a2 a3 =>
      obtain ⟨N1, y1, bN1, R1, i1, t1, k1⟩ := inc Pp h.iP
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
        have hd0 : d0 <= S0 := by rw [← ed]; exact he
        obtain ⟨N2, y, bN2, R2, yS, _, yR, _, _, _, yk⟩ := Found.Pnp1022.popstep_yesB xs q (Pp + 7) k i t cs R tmp tm s1 s2 yP nP S O eP zP wP ok bad
          h.sP P d0 a1 a2 a3 _ rest s ov hk' y1 (hpre y1 i1) t1 z4 yR0 ytp ytm yS0 yO0 S0 hd0
          (by rw [tr y1 k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)]; exact h1')
          (by rw [tr y1 k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)]; exact h2')
        refine ⟨N1 + N2, y, fin _ _ _ _ _ _ _ _ bN1 bN2 (by rw [ed]; exact Nat.le_refl _) (cRE_mono S0 _ _ d0 hd0), ?_, ?_, yR, ?_⟩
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
        obtain ⟨N2, y, bN2, R2, yS, yR, _, _, _, yk⟩ := Found.Pnp1022.popstep_noB xs q (Pp + 7) k i t cs R tmp tm s1 s2 yP nP S O eP zP wP ok bad
          h.sP P e d0 a1 a2 a3 ne _ rest s hk y1 (hpre y1 i1) t1 z4 yR0 ytp ytm yS0 S0 he
          (by rw [tr y1 k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)]; exact h1')
          (by rw [tr y1 k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)]; exact h2')
        refine ⟨N1 + N2, y, fin _ _ _ _ _ _ _ _ bN1 bN2 (Nat.le_refl _) (cRE_mono S0 _ _ d0 he), ?_, ?_, yR, ?_⟩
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
      exact ⟨1, x, one_le _ _ _, irun1_jmp xs q Pj ok h.jJ x, by rw [hS]; rfl, hR, fun _ _ _ => rfl⟩
  | rdx kf e a2 a3 a4 =>
    obtain ⟨N1, y1, bN1, R1, i1, t1, k1⟩ := inc Pr h.iR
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
      have hd0 : d0 <= S0 := by rw [← ed]; exact he
      obtain ⟨N2, y, bN2, R2, yS, _, yR, _, _, _, yk⟩ := Found.Pnp1107.rdstep3_yesB xs q (Pr + 7) k i t cs R tmp tm s1 s2 yR nR S O ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N ok bad
        h.sR P5 [kf, e, a2, a3, a4] rfl d0 ed _ rest s ov hk y1 (hpre y1 i1) t1 z5 yR0 ytp ytm yS0 yO0 S0 hd0
        (by rw [tr y1 k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)]; exact h1')
          (by rw [tr y1 k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)]; exact h2')
      refine ⟨N1 + N2, y, fin5 _ _ _ _ _ _ _ _ bN1 bN2 (Nat.le_refl _) (cRE_mono S0 _ _ d0 hd0), ?_, by rw [yS]; rfl, yR, ?_⟩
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
      obtain ⟨N2, y, bN2, R2, yS, yR, _, _, _, yk⟩ := Found.Pnp1107.rdstep3_noB xs q (Pr + 7) k i t cs R tmp tm s1 s2 yR nR S O ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N ok bad
        h.sR P5 [kf, e, a2, a3, a4] rfl d0 ne _ rest s hk y1 (hpre y1 i1) t1 z5 yR0 ytp ytm yS0 S0 he
        (by rw [tr y1 k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)]; exact h1')
          (by rw [tr y1 k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)]; exact h2')
      refine ⟨N1 + N2, y, fin _ _ _ _ _ _ _ _ bN1 bN2 (Nat.le_refl _) (cRE_mono S0 _ _ d0 he), ?_, by rw [yS]; rfl, yR, ?_⟩
      · show IRuns xs q _ Pr x (match Nat.beq e d0 with
          | true => chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s))
          | false => ok) y
        rw [eb]; exact iruns_seq xs q N1 N2 Pr (Pr + 7) _ x y1 y R1 R2
      · intro r' W rR
        obtain ⟨ri, rt, rf, rtp, rm, r1, r2, _, _⟩ := W
        rw [yk r' ri rt rf rR rtp rm r1 r2]
        exact k1 r' ri rt

end Found.Pnp1025

#print axioms Found.Pnp1025.inc_oneB
#print axioms Found.Pnp1025.cRE_mono
#print axioms Found.Pnp1025.e7
#print axioms Found.Pnp1025.fin
#print axioms Found.Pnp1025.fin5
#print axioms Found.Pnp1025.one_le
#print axioms Found.Pnp1025.effkind_runB
