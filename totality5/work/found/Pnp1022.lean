/-
  T330 piece 1022. found/Pnp1022 -- the pop step within a step bound (route (a)-2, route R1, the
  time count (viii): the pop step of Pnp919 reads four fields (at most costF of the fields plus 6
  ones of the position register, Pnp849) and runs the pop effect within cRE S0 e d0 + 2 steps
  (Pnp1019)).

  fields4B, popstep_yesB, popstep_noB: fields4, popstep_yes, popstep_no of Pnp919 with the bound.
    * fields4B, popstep_yesB, popstep_noB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp919
import found.Pnp1021

namespace Found.Pnp1022

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (tl)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp849 (FieldsR Fresh fieldsR_run nthN)
open Found.Pnp864 (encOut)
open Found.Pnp894 (RD)
open Found.Pnp895 (chkL)
open Found.Pnp900 (PopEffAt SD)
open Found.Pnp919 (PopStepAt PR Avoid7)

theorem fields4B (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat) (h : FieldsR q o k i t cs 4)
    (it : Nat.beq i t = false) (fi : Fresh cs i 4) (ft : Fresh cs t 4)
    (hd : forall m m', m < 4 -> m' < 4 -> m' < m -> Nat.beq (cs m) (cs m') = false)
    (e a1 a2 a3 : Nat) (pre rest : List Bool) (hk : nthS xs k = some (pre ++ unAs [e, a1, a2, a3] rest))
    (x : Nat -> List Bool) (hx : binV (x i) = pre.length) (ht : x t = []) (hz : forall m, m < 4 -> x (cs m) = []) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF [e, a1, a2, a3] + 6 * Found.Pnp819.ones (x i) /\
      IRuns xs q N o x (o + 17 * 4) y /\ binV (y i) = pre.length + lenF [e, a1, a2, a3] /\
      y t = [] /\ (forall m, m < 4 -> y (cs m) = trs (nthN [e, a1, a2, a3] m)) /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 4 -> y r = x r := by
  obtain ⟨N, y, bN, R, yi, yt, yc, yk⟩ := fieldsR_run xs q k i t it rest [e, a1, a2, a3] cs o pre x h fi ft hd hk hx ht
  exact ⟨N, y, Nat.le_trans (Nat.le_add_right N _) bN, R, yi, yt, fun m hm => by rw [yc m hm, hz m hm, Found.Pnp785.app_nil'], yk⟩

theorem popstep_yesB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no S O eE e0 e1 ok bad : Nat) (h : PopStepAt q o k i t cs R tmp tm s1 s2 yes no S O eE e0 e1 ok bad)
    (P : PR i t cs R tmp tm s1 s2 S O) (d0 a1 a2 a3 : Nat) (pre rest s : List Bool) (ov : Option Bool)
    (hk : nthS xs k = some (pre ++ unAs [d0, a1, a2, a3] rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 4 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) (hO : x O = encOut ov) (S0 : Nat) (he : d0 <= S0) (h1 : (x s1).length <= S0)
    (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF [d0, a1, a2, a3] + 6 * Found.Pnp819.ones (x i) +
      (Found.Pnp1018.cRE S0 d0 d0 + 2) /\ IRuns xs q N o x (chkL ok bad ov s) y /\ y S = tl s /\ y O = [] /\
      y R = trs d0 /\ binV (y i) = pre.length + lenF [d0, a1, a2, a3] /\ y t = [] /\
      (forall m, 0 < m -> m < 4 -> y (cs m) = trs (nthN [d0, a1, a2, a3] m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 4 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r S = false -> Nat.beq r O = false -> y r = x r) := by
  obtain ⟨N1, y1, bN1, R1, i1, t1, c1, k1⟩ := fields4B xs q o k i t cs h.fr P.it P.fi P.ft P.hd d0 a1 a2 a3 pre rest hk x hx ht hz
  have fr : forall r, (forall m, m < 4 -> Nat.beq r (cs m) = false) -> Fresh cs r 4 := fun r hr => hr
  have kR : y1 R = x R := k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.fR
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).1)
  have ktp : y1 tmp = x tmp := k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.ft
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.1)
  have ktm : y1 tm = x tm := k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm') (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.fm
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.1)
  have kS : y1 S = x S := k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS) (fun m hm => by
    cases m with
    | zero => exact P.E.sf
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.2.2.1)
  have kO : y1 O = x O := k1 O (beq_symm _ _ P.iO) (beq_symm _ _ P.tO) (fun m hm => by
    cases m with
    | zero => exact P.E2.sf
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.2.2.2)
  have ks1 : y1 s1 = x s1 := k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.f1
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.1)
  have ks2 : y1 s2 = x s2 := k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.f2
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.2.1)
  obtain ⟨N2, y, bN2, R2, yS, yO, yR, yk⟩ := Found.Pnp1019.popeff_yesB xs q (o + 17 * 4) (cs 0) R tmp tm s1 s2 yes no S O eE e0 e1 ok bad h.pe
    P.D P.E P.E2 P.SO d0 s ov y1 (c1 0 (Nat.succ_pos 3)) (by rw [kR]; exact hR) (by rw [ktp]; exact htp)
    (by rw [ktm]; exact hm) (by rw [kS]; exact hS) (by rw [kO]; exact hO) S0 he (by rw [ks1]; exact h1) (by rw [ks2]; exact h2)
  refine ⟨N1 + N2, y, Nat.add_le_add bN1 bN2, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, yS, yO, yR, ?_, ?_, ?_, ?_⟩
  · rw [yk i P.I.if' P.I.iR P.I.itm P.I.im P.I.i1 P.I.i2 P.I.iS P.iO]; exact i1
  · rw [yk t P.I.tf P.I.tR P.I.ttm P.I.tm' P.I.t1 P.I.t2 P.I.tS P.tO]; exact t1
  · intro m hm0 hm
    have A := P.cR m hm0 hm
    rw [yk (cs m) (P.hd m 0 hm (Nat.succ_pos 3) hm0) A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1 A.2.2.2.2.2.1 A.2.2.2.2.2.2]
    exact c1 m hm
  · intro r ri rt rf rR rtp rm r1 r2 rS rO
    rw [yk r (rf 0 (Nat.succ_pos 3)) rR rtp rm r1 r2 rS rO]
    exact k1 r ri rt rf

theorem popstep_noB (xs : List (List Bool)) (q : List IIns) (o k i t : Nat) (cs : Nat -> Nat)
    (R tmp tm s1 s2 yes no S O eE e0 e1 ok bad : Nat) (h : PopStepAt q o k i t cs R tmp tm s1 s2 yes no S O eE e0 e1 ok bad)
    (P : PR i t cs R tmp tm s1 s2 S O) (e d0 a1 a2 a3 : Nat) (ne : e = d0 -> False) (pre rest s : List Bool)
    (hk : nthS xs k = some (pre ++ unAs [e, a1, a2, a3] rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hz : forall m, m < 4 -> x (cs m) = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = [])
    (hS : x S = s) (S0 : Nat) (he : e <= S0) (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF [e, a1, a2, a3] + 6 * Found.Pnp819.ones (x i) +
      (Found.Pnp1018.cRE S0 e d0 + 2) /\ IRuns xs q N o x ok y /\ y S = s /\
      y R = trs d0 /\ binV (y i) = pre.length + lenF [e, a1, a2, a3] /\ y t = [] /\
      (forall m, 0 < m -> m < 4 -> y (cs m) = trs (nthN [e, a1, a2, a3] m)) /\
      (forall r, Nat.beq r i = false -> Nat.beq r t = false -> Fresh cs r 4 -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        y r = x r) := by
  obtain ⟨N1, y1, bN1, R1, i1, t1, c1, k1⟩ := fields4B xs q o k i t cs h.fr P.it P.fi P.ft P.hd e a1 a2 a3 pre rest hk x hx ht hz
  have kR : y1 R = x R := k1 R (beq_symm _ _ P.I.iR) (beq_symm _ _ P.I.tR) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.fR
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).1)
  have ktp : y1 tmp = x tmp := k1 tmp (beq_symm _ _ P.I.itm) (beq_symm _ _ P.I.ttm) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.ft
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.1)
  have ktm : y1 tm = x tm := k1 tm (beq_symm _ _ P.I.im) (beq_symm _ _ P.I.tm') (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.fm
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.1)
  have kS : y1 S = x S := k1 S (beq_symm _ _ P.I.iS) (beq_symm _ _ P.I.tS) (fun m hm => by
    cases m with
    | zero => exact P.E.sf
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.2.2.1)
  have ks1 : y1 s1 = x s1 := k1 s1 (beq_symm _ _ P.I.i1) (beq_symm _ _ P.I.t1) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.f1
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.1)
  have ks2 : y1 s2 = x s2 := k1 s2 (beq_symm _ _ P.I.i2) (beq_symm _ _ P.I.t2) (fun m hm => by
    cases m with
    | zero => exact beq_symm _ _ P.D.f2
    | succ m => exact beq_symm _ _ (P.cR (m + 1) (Nat.succ_pos m) hm).2.2.2.2.1)
  obtain ⟨N2, y, bN2, R2, yS, yR, yk⟩ := Found.Pnp1019.popeff_noB xs q (o + 17 * 4) (cs 0) R tmp tm s1 s2 yes no S O eE e0 e1 ok bad h.pe
    P.D P.E e d0 ne s y1 (c1 0 (Nat.succ_pos 3)) (by rw [kR]; exact hR) (by rw [ktp]; exact htp)
    (by rw [ktm]; exact hm) (by rw [kS]; exact hS) S0 he (by rw [ks1]; exact h1) (by rw [ks2]; exact h2)
  refine ⟨N1 + N2, y, Nat.add_le_add bN1 bN2, iruns_seq xs q N1 N2 o _ _ x y1 y R1 R2, yS, yR, ?_, ?_, ?_, ?_⟩
  · rw [yk i P.I.if' P.I.iR P.I.itm P.I.im P.I.i1 P.I.i2]; exact i1
  · rw [yk t P.I.tf P.I.tR P.I.ttm P.I.tm' P.I.t1 P.I.t2]; exact t1
  · intro m hm0 hm
    have A := P.cR m hm0 hm
    rw [yk (cs m) (P.hd m 0 hm (Nat.succ_pos 3) hm0) A.1 A.2.1 A.2.2.1 A.2.2.2.1 A.2.2.2.2.1]
    exact c1 m hm
  · intro r ri rt rf rR rtp rm r1 r2
    rw [yk r (rf 0 (Nat.succ_pos 3)) rR rtp rm r1 r2]
    exact k1 r ri rt rf

end Found.Pnp1022

#print axioms Found.Pnp1022.fields4B
#print axioms Found.Pnp1022.popstep_yesB
#print axioms Found.Pnp1022.popstep_noB
