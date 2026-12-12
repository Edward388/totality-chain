/-
  T330 piece 1024. found/Pnp1024 -- the read step within a step bound (route (a)-2, route R1, the
  time count (viii): the read effect of Pnp901 runs the register-number test of Pnp1018 and at most
  two more instructions; the read step of Pnp921 reads five fields first (Pnp849)).

  rdeff_yesB, rdeff_noB, fields5B, rdstep_yesB, rdstep_noB: the lemmas of Pnp901 and Pnp921 with
  step bounds.
    * rdeff_yesB, rdeff_noB, fields5B, rdstep_yesB, rdstep_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp921
import found.Pnp1022

namespace Found.Pnp1024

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
open Found.Pnp901 (RdEffAt)
open Found.Pnp919 (Avoid7)
open Found.Pnp921 (RdStepAt PR5 fresh_of)

theorem rdeff_yesB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad : Nat)
    (h : RdEffAt q o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad) (D : RD f R tmp tm s1 s2)
    (E : SD S f R tmp tm s1 s2) (E2 : SD O f R tmp tm s1 s2) (hSO : Nat.beq S O = false)
    (d0 : Nat) (s : List Bool) (ov : Option Bool) (x : Nat -> List Bool) (hf : x f = trs d0) (hR : x R = trs d0)
    (ht : x tmp = []) (hm : x tm = []) (hS : x S = s) (hO : x O = encOut ov) (S0 : Nat) (he : d0 <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 d0 d0 + 2 /\ IRuns xs q N o x (chkV ok bad ov (strAt xs k (binV s))) y /\ y S = s /\
      y O = [] /\ y R = trs d0 /\ forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false ->
        Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> Nat.beq r O = false -> y r = x r := by
  obtain ⟨N, y1, bN, R1, a1, _, _, _, _, _, k1⟩ := Found.Pnp1018.regeq_yesB xs q o f R tmp tm s1 s2 yes no h.re D d0 S0 x hf hR ht hm he h1 h2
  have yS : y1 S = s := by rw [k1 S E.sf E.sR E.st E.sm E.s1 E.s2]; exact hS
  have yO : y1 O = encOut ov := by rw [k1 O E2.sf E2.sR E2.st E2.sm E2.s1 E2.s2]; exact hO
  obtain ⟨y, R2, a2, b2, k2⟩ := rdchk_run xs q (yes + 4) k S O eE e0 e1 ok bad h.rc hSO ov y1 yO
  rw [yS] at R2 a2
  refine ⟨_, y, Nat.add_le_add_right bN 2, iruns_seq xs q N 2 o (yes + 4) _ x y1 y R1 R2, a2, b2, ?_, ?_⟩
  · rw [k2 R (beq_symm _ _ E2.sR)]; exact a1
  · intro r rf rR rt rm r1 r2 rO
    rw [k2 r rO]; exact k1 r rf rR rt rm r1 r2

theorem rdeff_noB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad : Nat)
    (h : RdEffAt q o f R tmp tm s1 s2 yes no k S O eE e0 e1 ok bad) (D : RD f R tmp tm s1 s2)
    (e d0 : Nat) (ne : e = d0 -> False) (x : Nat -> List Bool)
    (hf : x f = trs e) (hR : x R = trs d0) (ht : x tmp = []) (hm : x tm = []) (S0 : Nat) (he : e <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp1018.cRE S0 e d0 + 2 /\ IRuns xs q N o x ok y /\ y R = trs d0 /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨N, y1, bN, R1, a1, _, _, _, _, _, k1⟩ := Found.Pnp1018.regeq_noB xs q o f R tmp tm s1 s2 yes no h.re D e d0 S0 ne x hf hR ht hm he h1 h2
  exact ⟨_, y1, Nat.le_trans (Nat.add_le_add_right bN 1) (Nat.le_succ _), iruns_seq xs q N 1 o (no + 4) ok x y1 y1 R1 (irun1_jmp xs q (no + 4) ok h.jn y1), a1, k1⟩

theorem fields5B (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat) (h : FieldsR q o k i t cs 5)
    (it : Nat.beq i t = false) (fi : Fresh cs i 5) (ft : Fresh cs t 5)
    (hd : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs m) (cs m') = false)
    (l : List Nat) (hl : l.length = 5) (pre rest : List Bool) (hk : nthS xs k = some (pre ++ unAs l rest))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF l + 6 * Found.Pnp819.ones (x i) /\ IRuns xs q N o x (o + 17 * 5) y /\ binV (y i) = pre.length + lenF l /\
      y t = [] /\ (forall m, m < 5 -> y (cs m) = trs (nthN l m)) /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> y r = x r := by
  rw [← hl] at h fi ft hd hz
  obtain ⟨N, y, bN, R, yi, yt, yc, yk⟩ := fieldsR_run xs q k i t it rest l cs o pre x h fi ft hd hk hx ht
  refine ⟨N, y, Nat.le_trans (Nat.le_add_right N _) bN, ?_, yi, yt, fun m hm => ?_, fun r ri rt rf => yk r ri rt (by rw [hl]; exact rf)⟩
  · rw [← hl]; exact R
  · rw [← hl] at hm
    rw [yc m hm, hz m hm, Found.Pnp785.app_nil']

theorem rdstep_yesB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad : Nat)
    (h : RdStepAt q o k i t cs R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad)
    (P : PR5 i t cs R tmp tm s1 s2 S O) (l : List Nat) (hl : l.length = 5) (d0 : Nat) (h1 : nthN l 1 = d0)
    (pre rest s : List Bool) (ov : Option Bool)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) (hO : x O = encOut ov) (S0 : Nat) (he : d0 <= S0) (h1' : (x s1).length <= S0)
    (h2' : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF l + 6 * Found.Pnp819.ones (x i) +
      (Found.Pnp1018.cRE S0 d0 d0 + 2) /\ IRuns xs q N o x (chkV ok bad ov (strAt xs ku (binV s))) y /\ y S = s /\
      y O = [] /\ y R = trs d0 /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, (m = 1 -> False) -> m < 5 -> y (cs m) = trs (nthN l m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r O = false -> y r = x r) := by
  obtain ⟨N1, y1, bN1, R1, i1, t1, c1, k1⟩ := fields5B xs q o k i t cs h.fr P.it P.fi P.ft P.hd l hl pre rest hk x hx ht hz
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
  have f1 : y1 (cs 1) = trs d0 := by rw [c1 1 (Nat.le_of_ble_eq_true rfl), h1]
  have ks1 : y1 s1 = x s1 := k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)
    (fresh_of cs 1 s1 P.D.f1 (fun m ne hm => (P.cR m ne hm).2.2.2.1))
  have ks2 : y1 s2 = x s2 := k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)
    (fresh_of cs 1 s2 P.D.f2 (fun m ne hm => (P.cR m ne hm).2.2.2.2.1))
  obtain ⟨N2, y, bN2, R2, yS, yO, yR, yk⟩ := Found.Pnp1024.rdeff_yesB xs q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad
    h.re P.D P.E P.E2 P.SO d0 s ov y1 f1 (by rw [kR]; exact hR) (by rw [ktp]; exact htp)
    (by rw [ktm]; exact hm) (by rw [kS]; exact hS) (by rw [kO]; exact hO) S0 he (by rw [ks1]; exact h1') (by rw [ks2]; exact h2')
  refine ⟨N1 + N2, y, Nat.add_le_add bN1 bN2, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, yS, yO, yR, ?_, ?_, ?_, ?_⟩
  · rw [yk i P.I.if' P.I.iR P.I.itm P.I.im P.I.i1 P.I.i2 P.iO]; exact i1
  · rw [yk t P.I.tf P.I.tR P.I.ttm P.I.tm' P.I.t1 P.I.t2 P.tO]; exact t1
  · intro m ne hm
    have A := P.cR m ne hm
    have d1 : Nat.beq (cs m) (cs 1) = false := by
      cases Nat.lt_or_ge m 1 with
      | inl lt => exact beq_symm _ _ (P.hd 1 m (Nat.le_of_ble_eq_true rfl) hm lt)
      | inr ge =>
        cases Nat.lt_or_ge 1 m with
        | inl gt => exact P.hd m 1 hm (Nat.le_of_ble_eq_true rfl) gt
        | inr le => exact absurd (Nat.le_antisymm ge le).symm (fun e => ne e)
    rw [yk (cs m) d1 A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2.2]
    exact c1 m hm
  · intro r ri rt rf rR rtp rm r1 r2 rO
    rw [yk r (rf 1 (Nat.le_of_ble_eq_true rfl)) rR rtp rm r1 r2 rO]
    exact k1 r ri rt rf

theorem rdstep_noB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad : Nat)
    (h : RdStepAt q o k i t cs R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad)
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
  obtain ⟨N1, y1, bN1, R1, i1, t1, c1, k1⟩ := fields5B xs q o k i t cs h.fr P.it P.fi P.ft P.hd l hl pre rest hk x hx ht hz
  have kR : y1 R = x R := k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)
    (fresh_of cs 1 R P.D.fR (fun m ne hm => (P.cR m ne hm).1))
  have ktp : y1 tmp = x tmp := k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)
    (fresh_of cs 1 tmp P.D.ft (fun m ne hm => (P.cR m ne hm).2.1))
  have ktm : y1 tm = x tm := k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')
    (fresh_of cs 1 tm P.D.fm (fun m ne hm => (P.cR m ne hm).2.2.1))
  have kS : y1 S = x S := k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)
    (fresh_of cs 1 S (beq_symm _ _ P.E.sf) (fun m ne hm => (P.cR m ne hm).2.2.2.2.2.1))
  have f1 : y1 (cs 1) = trs (nthN l 1) := c1 1 (Nat.le_of_ble_eq_true rfl)
  have ks1 : y1 s1 = x s1 := k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1)
    (fresh_of cs 1 s1 P.D.f1 (fun m ne hm => (P.cR m ne hm).2.2.2.1))
  have ks2 : y1 s2 = x s2 := k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2)
    (fresh_of cs 1 s2 P.D.f2 (fun m ne hm => (P.cR m ne hm).2.2.2.2.1))
  obtain ⟨N2, y, bN2, R2, yR, yk⟩ := Found.Pnp1024.rdeff_noB xs q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad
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
    exact c1 m hm
  · intro r ri rt rf rR rtp rm r1 r2
    rw [yk r (rf 1 (Nat.le_of_ble_eq_true rfl)) rR rtp rm r1 r2]
    exact k1 r ri rt rf

end Found.Pnp1024

#print axioms Found.Pnp1024.rdeff_yesB
#print axioms Found.Pnp1024.rdeff_noB
#print axioms Found.Pnp1024.fields5B
#print axioms Found.Pnp1024.rdstep_yesB
#print axioms Found.Pnp1024.rdstep_noB
