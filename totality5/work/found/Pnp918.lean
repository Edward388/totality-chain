/-
  T330 piece 918. found/Pnp918 -- the push case of the register pass, from the instruction string
  (route (a)-2, route R1: at a push exit of the kind branch, the register field is read into f
  (Pnp849, one field) and the push replay of Pnp900 runs).

  PushStepAt: the field read at o into f (exit o + 17) and the push replay at o + 17. If string k
  is pre ++ unAs [e] rest, the position is at |pre|, f, tmp, tm, t are empty, R holds d0 ones and
  S holds s, the run reaches d with S = selR (Nat.beq e d0) (b :: s) s, R kept, the position at
  |pre| + lenF [e], f, tmp, tm, s1, s2, t empty and every other register kept (pushstep_run).
    * PushStepAt, IT; pushstep_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp900
import found.Pnp873

namespace Found.Pnp918

open Found.Pnp20 (selR)
open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp849 (FieldsR Fresh fieldsR_run)
open Found.Pnp894 (RD)
open Found.Pnp900 (PushEffAt SD pusheff_run)

structure PushStepAt (q : List IIns) (o k i t f R tmp tm s1 s2 yes no S d : Nat) (b : Bool) : Prop where
  fr : FieldsR q o k i t (fun _ => f) 1
  pe : PushEffAt q (o + 17 * 1) f R tmp tm s1 s2 yes no S d b

/-- The position registers i and t are not among the seven registers of the replay. -/
structure IT (i t f R tmp tm s1 s2 S : Nat) : Prop where
  it : Nat.beq i t = false
  if' : Nat.beq i f = false
  iR : Nat.beq i R = false
  itm : Nat.beq i tmp = false
  im : Nat.beq i tm = false
  i1 : Nat.beq i s1 = false
  i2 : Nat.beq i s2 = false
  iS : Nat.beq i S = false
  tf : Nat.beq t f = false
  tR : Nat.beq t R = false
  ttm : Nat.beq t tmp = false
  tm' : Nat.beq t tm = false
  t1 : Nat.beq t s1 = false
  t2 : Nat.beq t s2 = false
  tS : Nat.beq t S = false

theorem pushstep_run (xs : List (List Bool)) (q : List IIns) (o k i t f R tmp tm s1 s2 yes no S d : Nat) (b : Bool)
    (h : PushStepAt q o k i t f R tmp tm s1 s2 yes no S d b) (D : RD f R tmp tm s1 s2) (E : SD S f R tmp tm s1 s2)
    (I : IT i t f R tmp tm s1 s2 S) (e d0 : Nat) (pre rest s : List Bool)
    (hk : nthS xs k = some (pre ++ unAs [e] rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hf : x f = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = []) (hS : x S = s) :
    Exists fun N => Exists fun y => IRuns xs q N o x d y /\ y S = selR (Nat.beq e d0) (b :: s) s /\
      y R = trs d0 /\ binV (y i) = pre.length + lenF [e] /\ y t = [] /\ y f = [] /\ y tmp = [] /\ y tm = [] /\
      y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r f = false -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r S = false -> y r = x r := by
  have fr1 : forall r, Nat.beq r f = false -> Fresh (fun _ => f) r [e].length := fun r hr _ _ => hr
  obtain ⟨N1, y1, _, R1, i1, t1, c1, k1⟩ := fieldsR_run xs q k i t I.it rest [e] (fun _ => f) o pre x h.fr
    (fr1 i I.if') (fr1 t I.tf) (fun m m' hm _ hl => by
      cases m with
      | zero => exact absurd hl (Nat.not_lt_zero _)
      | succ m => exact absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)) hk hx ht
  have yf : y1 f = trs e := by
    have := c1 0 (Nat.succ_pos 0)
    rw [this, hf, Found.Pnp785.app_nil']; rfl
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r f = false -> y1 r = x r :=
    fun r ri rt rf => k1 r ri rt (fr1 r rf)
  obtain ⟨N2, y, R2, yS, yR, yfe, ytp, ytm, y1', y2', yk⟩ := pusheff_run xs q (o + 17 * 1) f R tmp tm s1 s2 yes no S d b
    h.pe D E e d0 s y1 yf
    (by rw [kk R (beq_symm _ _ I.iR) (beq_symm _ _ I.tR) (beq_symm _ _ D.fR)]; exact hR)
    (by rw [kk tmp (beq_symm _ _ I.itm) (beq_symm _ _ I.ttm) (beq_symm _ _ D.ft)]; exact htp)
    (by rw [kk tm (beq_symm _ _ I.im) (beq_symm _ _ I.tm') (beq_symm _ _ D.fm)]; exact hm)
    (by rw [kk S (beq_symm _ _ I.iS) (beq_symm _ _ I.tS) E.sf]; exact hS)
  refine ⟨N1 + N2, y, iruns_seq xs q N1 N2 o (o + 17 * 1) d x y1 y R1 R2, yS, yR, ?_, ?_, yfe, ytp, ytm, y1', y2', ?_⟩
  · rw [yk i I.if' I.iR I.itm I.im I.i1 I.i2 I.iS]; exact i1
  · rw [yk t I.tf I.tR I.ttm I.tm' I.t1 I.t2 I.tS]; exact t1
  · intro r ri rt rf rR rtp rm r1 r2 rS
    rw [yk r rf rR rtp rm r1 r2 rS]
    exact kk r ri rt rf

end Found.Pnp918

#print axioms Found.Pnp918.pushstep_run
