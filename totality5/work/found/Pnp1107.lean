/-
  T330 piece 1107. found/Pnp1107 -- the read step over three strings (route (a)-2, route R1: as the
  read step of Pnp921/Pnp1024, the five fields k, i, e, z, w of a simulated rdx are read into
  cs 0, ..., cs 4; the read replay then runs the three-string effect of Pnp1106 with the
  string-number register kr = cs 0, so the replayed read is checked against string
  dsel ku0 ku1 ku2 kuN k of the universal machine, k the string number in the instruction).

  RdStep3At: the field reads and the three-string effect. kd: the separation of cs 0 from PR5.
  rdstep3_yesB, rdstep3_noB: the two outcomes with step bounds.
    * RdStep3At, kd; rdstep3_yesB, rdstep3_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1106

namespace Found.Pnp1107

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp849 (FieldsR Fresh fieldsR_run nthN)
open Found.Pnp864 (encOut)
open Found.Pnp894 (RegEqAt RD)
open Found.Pnp897 (RdChkAt chkV rdchk_run)
open Found.Pnp900 (SD)
open Found.Pnp919 (Avoid7)
open Found.Pnp921 (PR5 fresh_of)
open Found.Pnp1103 (dsel)
open Found.Pnp1106 (RdEff3At KD)
open Found.Pnp1024 (fields5B)

structure RdStep3At (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat) : Prop where
  fr : FieldsR q o k i t cs 5
  re : RdEff3At q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no (cs 0) S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad

theorem kd (i t : Nat) (cs : Nat -> Nat) (R tmp tm s1 s2 S O : Nat) (P : PR5 i t cs R tmp tm s1 s2 S O) :
    KD (cs 0) (cs 1) R tmp tm s1 s2 S O :=
  have A := P.cR 0 (fun e => Nat.noConfusion e) (Nat.le_of_ble_eq_true rfl)
  ⟨beq_symm _ _ (P.hd 1 0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)),
    A.1, A.2.1, A.2.2.1, A.2.2.2.1, A.2.2.2.2.1, A.2.2.2.2.2.1, A.2.2.2.2.2.2⟩

theorem rdstep3_yesB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat)
    (h : RdStep3At q o k i t cs R tmp tm s1 s2 yes no S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad)
    (P : PR5 i t cs R tmp tm s1 s2 S O) (l : List Nat) (hl : l.length = 5) (d0 : Nat) (h1 : nthN l 1 = d0)
    (pre rest s : List Bool) (ov : Option Bool)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) (hO : x O = encOut ov) (S0 : Nat) (he : d0 <= S0) (h1' : (x s1).length <= S0)
    (h2' : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF l + 6 * Found.Pnp819.ones (x i) +
      (Found.Pnp1018.cRE S0 d0 d0 + 5) /\ IRuns xs q N o x (chkV ok bad ov (strAt xs (dsel ku0 ku1 ku2 kuN (nthN l 0)) (binV s))) y /\ y S = s /\
      y O = [] /\ y R = trs d0 /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, (m = 1 -> False) -> (m = 0 -> False) -> m < 5 -> y (cs m) = trs (nthN l m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r O = false -> y r = x r) := by
  obtain ⟨N1, y1, bN1, R1, i1, t1, cc1, k1⟩ := fields5B xs q o k i t cs h.fr P.it P.fi P.ft P.hd l hl pre rest hk x hx ht hz
  have kR : y1 R = x R := k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)
    (fresh_of cs 1 R P.D.fR (fun m ne hm => (P.cR m ne hm).1))
  have ktp : y1 tmp = x tmp := k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)
    (fresh_of cs 1 tmp P.D.ft (fun m ne hm => (P.cR m ne hm).2.1))
  have ktm : y1 tm = x tm := k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')
    (fresh_of cs 1 tm P.D.fm (fun m ne hm => (P.cR m ne hm).2.2.1))
  have kS : y1 S = x S := k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)
    (fresh_of cs 1 S (beq_symm _ _ P.E.sf) (fun m ne hm => (P.cR m ne hm).2.2.2.2.2.1))
  have kO : y1 O = x O := k1 O (beq_symm _ _ P.iO) (beq_symm _ _ P.tO)
    (fresh_of cs 1 O (beq_symm _ _ P.E2.sf) (fun m ne hm => (P.cR m ne hm).2.2.2.2.2.2))
  have f1 : y1 (cs 1) = trs d0 := by rw [cc1 1 (Nat.le_of_ble_eq_true rfl), h1]
  have ks1 : y1 s1 = x s1 := k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)
    (fresh_of cs 1 s1 P.D.f1 (fun m ne hm => (P.cR m ne hm).2.2.2.1))
  have ks2 : y1 s2 = x s2 := k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)
    (fresh_of cs 1 s2 P.D.f2 (fun m ne hm => (P.cR m ne hm).2.2.2.2.1))
  have f0 : y1 (cs 0) = trs (nthN l 0) := cc1 0 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N2, y, bN2, R2, yS, yO, yR, yk⟩ := Found.Pnp1106.rdeff3_yesB xs q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no (cs 0) S O
    ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad h.re P.D P.E P.E2 (kd i t cs R tmp tm s1 s2 S O P) P.SO d0 (nthN l 0) s ov y1 f1 (by rw [kR]; exact hR) (by rw [ktp]; exact htp)
    (by rw [ktm]; exact hm) (by rw [kS]; exact hS) (by rw [kO]; exact hO) f0 S0 he (by rw [ks1]; exact h1') (by rw [ks2]; exact h2')
  refine ⟨N1 + N2, y, Nat.add_le_add bN1 bN2, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, yS, yO, yR, ?_, ?_, ?_, ?_⟩
  · rw [yk i P.I.if' P.I.iR P.I.itm P.I.im P.I.i1 P.I.i2 P.iO (P.fi 0 (Nat.le_of_ble_eq_true rfl))]; exact i1
  · rw [yk t P.I.tf P.I.tR P.I.ttm P.I.tm' P.I.t1 P.I.t2 P.tO (P.ft 0 (Nat.le_of_ble_eq_true rfl))]; exact t1
  · intro m ne ne0 hm
    have A := P.cR m ne hm
    have d1 : Nat.beq (cs m) (cs 1) = false := by
      cases Nat.lt_or_ge m 1 with
      | inl lt => exact beq_symm _ _ (P.hd 1 m (Nat.le_of_ble_eq_true rfl) hm lt)
      | inr ge =>
        cases Nat.lt_or_ge 1 m with
        | inl gt => exact P.hd m 1 hm (Nat.le_of_ble_eq_true rfl) gt
        | inr le => exact absurd (Nat.le_antisymm ge le).symm (fun e => ne e)
    have d0' : Nat.beq (cs m) (cs 0) = false := by
      cases m with
      | zero => exact absurd rfl ne0
      | succ m' => exact P.hd (m' + 1) 0 hm (Nat.le_of_ble_eq_true rfl) (Nat.succ_le_succ (Nat.zero_le m'))
    rw [yk (cs m) d1 A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2.2 d0']
    exact cc1 m hm
  · intro r ri rt rf rR rtp rm r1 r2 rO
    rw [yk r (rf 1 (Nat.le_of_ble_eq_true rfl)) rR rtp rm r1 r2 rO (rf 0 (Nat.le_of_ble_eq_true rfl))]
    exact k1 r ri rt rf

theorem rdstep3_noB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad : Nat)
    (h : RdStep3At q o k i t cs R tmp tm s1 s2 yes no S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad)
    (P : PR5 i t cs R tmp tm s1 s2 S O) (l : List Nat) (hl : l.length = 5) (d0 : Nat) (ne : nthN l 1 = d0 -> False)
    (pre rest s : List Bool)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) (S0 : Nat) (he : nthN l 1 <= S0) (h1' : (x s1).length <= S0) (h2' : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF l + 6 * Found.Pnp819.ones (x i) +
      (Found.Pnp1018.cRE S0 (nthN l 1) d0 + 2) /\ IRuns xs q N o x ok y /\ y S = s /\ y R = trs d0 /\
      binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, (m = 1 -> False) -> m < 5 -> y (cs m) = trs (nthN l m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        y r = x r) := by
  obtain ⟨N1, y1, bN1, R1, i1, t1, cc1, k1⟩ := fields5B xs q o k i t cs h.fr P.it P.fi P.ft P.hd l hl pre rest hk x hx ht hz
  have kR : y1 R = x R := k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)
    (fresh_of cs 1 R P.D.fR (fun m ne hm => (P.cR m ne hm).1))
  have ktp : y1 tmp = x tmp := k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)
    (fresh_of cs 1 tmp P.D.ft (fun m ne hm => (P.cR m ne hm).2.1))
  have ktm : y1 tm = x tm := k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')
    (fresh_of cs 1 tm P.D.fm (fun m ne hm => (P.cR m ne hm).2.2.1))
  have kS : y1 S = x S := k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)
    (fresh_of cs 1 S (beq_symm _ _ P.E.sf) (fun m ne hm => (P.cR m ne hm).2.2.2.2.2.1))
  have f1 : y1 (cs 1) = trs (nthN l 1) := cc1 1 (Nat.le_of_ble_eq_true rfl)
  have ks1 : y1 s1 = x s1 := k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)
    (fresh_of cs 1 s1 P.D.f1 (fun m ne hm => (P.cR m ne hm).2.2.2.1))
  have ks2 : y1 s2 = x s2 := k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)
    (fresh_of cs 1 s2 P.D.f2 (fun m ne hm => (P.cR m ne hm).2.2.2.2.1))
  obtain ⟨N2, y, bN2, R2, yR, yk⟩ := Found.Pnp1106.rdeff3_noB xs q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no (cs 0) S O ku0 ku1 ku2 kuN c0 c1 c2 cN eE0 e00 e10 eE1 e01 e11 eE2 e02 e12 eEN e0N e1N ok bad
    h.re P.D (nthN l 1) d0 ne y1 f1 (by rw [kR]; exact hR) (by rw [ktp]; exact htp) (by rw [ktm]; exact hm)
    S0 he (by rw [ks1]; exact h1') (by rw [ks2]; exact h2')
  refine ⟨N1 + N2, y, Nat.add_le_add bN1 bN2, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, ?_, yR, ?_, ?_, ?_, ?_⟩
  · rw [yk S P.E.sf P.E.sR P.E.st P.E.sm P.E.s1 P.E.s2, kS]; exact hS
  · rw [yk i P.I.if' P.I.iR P.I.itm P.I.im P.I.i1 P.I.i2]; exact i1
  · rw [yk t P.I.tf P.I.tR P.I.ttm P.I.tm' P.I.t1 P.I.t2]; exact t1
  · intro m ne' hm
    have A := P.cR m ne' hm
    have d1 : Nat.beq (cs m) (cs 1) = false := by
      cases Nat.lt_or_ge m 1 with
      | inl lt => exact beq_symm _ _ (P.hd 1 m (Nat.le_of_ble_eq_true rfl) hm lt)
      | inr ge =>
        cases Nat.lt_or_ge 1 m with
        | inl gt => exact P.hd m 1 hm (Nat.le_of_ble_eq_true rfl) gt
        | inr le => exact absurd (Nat.le_antisymm ge le).symm (fun e => ne' e)
    rw [yk (cs m) d1 A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1]
    exact cc1 m hm
  · intro r ri rt rf rR rtp rm r1 r2
    rw [yk r (rf 1 (Nat.le_of_ble_eq_true rfl)) rR rtp rm r1 r2]
    exact k1 r ri rt rf

end Found.Pnp1107

#print axioms Found.Pnp1107.kd
#print axioms Found.Pnp1107.rdstep3_yesB
#print axioms Found.Pnp1107.rdstep3_noB
