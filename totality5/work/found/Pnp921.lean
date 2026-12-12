/-
  T330 piece 921. found/Pnp921 -- the read case of the register pass, from the instruction string
  (route (a)-2, route R1: at the rdx exit the five fields k, i, e, z, w are read into cs 0, ..., cs 4
  (Pnp849) and the read replay of Pnp901 runs on the index field cs 1; the string read by the
  universal machine is its own constant ku, the copy of this block for the string number in the
  field).

  RdStepAt: the field reads at o (exit o + 17 * 5) and the read replay at o + 17 * 5. With string k
  holding pre ++ unAs [kf, e, a2, a3, a4] rest at the position: when e = d0 the run reaches
  chkV ok bad ov (strAt xs ku (binV s)) with S kept (rdstep_yes); otherwise it reaches ok
  (rdstep_no). In both the position is past the fields and the field registers other than cs 1
  hold their fields.
    * RdStepAt, PR5; fields5, fresh_of, rdstep_yes, rdstep_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp919
import found.Pnp901

namespace Found.Pnp921

open Found.Pnp774 (IIns binV strAt)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp849 (FieldsR Fresh fieldsR_run nthN)
open Found.Pnp864 (encOut)
open Found.Pnp894 (RD)
open Found.Pnp897 (chkV)
open Found.Pnp900 (SD)
open Found.Pnp901 (RdEffAt rdeff_yes rdeff_no)
open Found.Pnp919 (Avoid7)

structure RdStepAt (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad : Nat) : Prop where
  fr : FieldsR q o k i t cs 5
  re : RdEffAt q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad

structure PR5 (i t : Nat) (cs : Nat -> Nat) (R tmp tm s1 s2 S O : Nat) : Prop where
  it : Nat.beq i t = false
  fi : Fresh cs i 5
  ft : Fresh cs t 5
  hd : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs m) (cs m') = false
  D : RD (cs 1) R tmp tm s1 s2
  E : SD S (cs 1) R tmp tm s1 s2
  E2 : SD O (cs 1) R tmp tm s1 s2
  SO : Nat.beq S O = false
  I : Found.Pnp918.IT i t (cs 1) R tmp tm s1 s2 S
  iO : Nat.beq i O = false
  tO : Nat.beq t O = false
  cR : forall m, (m = 1 -> False) -> m < 5 -> Avoid7 (cs m) R tmp tm s1 s2 S O

theorem fields5 (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat) (h : FieldsR q o k i t cs 5)
    (it : Nat.beq i t = false) (fi : Fresh cs i 5) (ft : Fresh cs t 5)
    (hd : forall m m', m < 5 -> m' < 5 -> m' < m -> Nat.beq (cs m) (cs m') = false)
    (l : List Nat) (hl : l.length = 5) (pre rest : List Bool) (hk : nthS xs k = some (pre ++ unAs l rest))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 17 * 5) y /\ binV (y i) = pre.length + lenF l /\
      y t = [] /\ (forall m, m < 5 -> y (cs m) = trs (nthN l m)) /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> y r = x r := by
  rw [← hl] at h fi ft hd hz
  obtain ⟨N, y, _, R, yi, yt, yc, yk⟩ := fieldsR_run xs q k i t it rest l cs o pre x h fi ft hd hk hx ht
  refine ⟨N, y, ?_, yi, yt, fun m hm => ?_, fun r ri rt rf => yk r ri rt (by rw [hl]; exact rf)⟩
  · rw [← hl]; exact R
  · rw [← hl] at hm
    rw [yc m hm, hz m hm, Found.Pnp785.app_nil']

/-- Every replay register is fresh for the field registers. -/
theorem fresh_of (cs : Nat -> Nat) (j : Nat) (r : Nat) (h0 : Nat.beq (cs j) r = false)
    (hm : forall m, (m = j -> False) -> m < 5 -> Nat.beq (cs m) r = false) : Fresh cs r 5 := fun m hm' => by
  cases Nat.decEq m j with
  | isTrue e => rw [e]; exact beq_symm _ _ h0
  | isFalse ne => exact beq_symm _ _ (hm m ne hm')

theorem rdstep_yes (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad : Nat)
    (h : RdStepAt q o k i t cs R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad)
    (P : PR5 i t cs R tmp tm s1 s2 S O) (l : List Nat) (hl : l.length = 5) (d0 : Nat) (h1 : nthN l 1 = d0)
    (pre rest s : List Bool) (ov : Option Bool)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) (hO : x O = encOut ov) :
    Exists fun N => Exists fun y => IRuns xs q N o x (chkV ok bad ov (strAt xs ku (binV s))) y /\ y S = s /\
      y O = [] /\ y R = trs d0 /\ binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, (m = 1 -> False) -> m < 5 -> y (cs m) = trs (nthN l m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r O = false -> y r = x r) := by
  obtain ⟨N1, y1, R1, i1, t1, c1, k1⟩ := fields5 xs q o k i t cs h.fr P.it P.fi P.ft P.hd l hl pre rest hk x hx ht hz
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
  obtain ⟨N2, y, R2, yS, yO, yR, yk⟩ := rdeff_yes xs q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad
    h.re P.D P.E P.E2 P.SO d0 s ov y1 f1 (by rw [kR]; exact hR) (by rw [ktp]; exact htp)
    (by rw [ktm]; exact hm) (by rw [kS]; exact hS) (by rw [kO]; exact hO)
  refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, yS, yO, yR, ?_, ?_, ?_, ?_⟩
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

theorem rdstep_no (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad : Nat)
    (h : RdStepAt q o k i t cs R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad)
    (P : PR5 i t cs R tmp tm s1 s2 S O) (l : List Nat) (hl : l.length = 5) (d0 : Nat) (ne : nthN l 1 = d0 -> False)
    (pre rest s : List Bool)
    (hk : nthS xs k = some (pre ++ unAs l rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 5 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) :
    Exists fun N => Exists fun y => IRuns xs q N o x ok y /\ y S = s /\ y R = trs d0 /\
      binV (y i) = pre.length + lenF l /\ y t = [] /\
      (forall m, (m = 1 -> False) -> m < 5 -> y (cs m) = trs (nthN l m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 5 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        y r = x r) := by
  obtain ⟨N1, y1, R1, i1, t1, c1, k1⟩ := fields5 xs q o k i t cs h.fr P.it P.fi P.ft P.hd l hl pre rest hk x hx ht hz
  have kR : y1 R = x R := k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR)
    (fresh_of cs 1 R P.D.fR (fun m ne hm => (P.cR m ne hm).1))
  have ktp : y1 tmp = x tmp := k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm)
    (fresh_of cs 1 tmp P.D.ft (fun m ne hm => (P.cR m ne hm).2.1))
  have ktm : y1 tm = x tm := k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm')
    (fresh_of cs 1 tm P.D.fm (fun m ne hm => (P.cR m ne hm).2.2.1))
  have kS : y1 S = x S := k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS)
    (fresh_of cs 1 S (beq_symm _ _ P.E.sf) (fun m ne hm => (P.cR m ne hm).2.2.2.2.2.1))
  have f1 : y1 (cs 1) = trs (nthN l 1) := c1 1 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N2, y, R2, yR, yk⟩ := rdeff_no xs q (o + 17 * 5) (cs 1) R tmp tm s1 s2 yes no ku S O eE e0 e1 ok bad
    h.re P.D (nthN l 1) d0 ne y1 f1 (by rw [kR]; exact hR) (by rw [ktp]; exact htp) (by rw [ktm]; exact hm)
  refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, ?_, yR, ?_, ?_, ?_, ?_⟩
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

end Found.Pnp921

#print axioms Found.Pnp921.fields5
#print axioms Found.Pnp921.fresh_of
#print axioms Found.Pnp921.rdstep_yes
#print axioms Found.Pnp921.rdstep_no
