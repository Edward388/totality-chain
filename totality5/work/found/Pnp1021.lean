/-
  T330 piece 1021. found/Pnp1021 -- the push step within a step bound (route (a)-2, route R1, the
  time count (viii): the push step of Pnp918 reads the register field (at most costF [e] + 6 ones
  of the position register, Pnp849) and runs the push effect within cRE S0 e d0 + 2 steps
  (Pnp1019)).

  pushstep_runB: pushstep_run of Pnp918 with the bound.
    * pushstep_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp918
import found.Pnp1019

namespace Found.Pnp1021

open Found.Pnp20 (selR)
open Found.Pnp774 (IIns binV)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp849 (FieldsR Fresh fieldsR_run)
open Found.Pnp894 (RD)
open Found.Pnp900 (PushEffAt SD)
open Found.Pnp918 (PushStepAt IT)

theorem pushstep_runB (xs : List (List Bool)) (q : List IIns) (o k i t f R tmp tm s1 s2 yes no S d : Nat) (b : Bool)
    (h : PushStepAt q o k i t f R tmp tm s1 s2 yes no S d b) (D : RD f R tmp tm s1 s2) (E : SD S f R tmp tm s1 s2)
    (I : IT i t f R tmp tm s1 s2 S) (e d0 : Nat) (pre rest s : List Bool)
    (hk : nthS xs k = some (pre ++ unAs [e] rest)) (x : Nat -> List Bool) (hx : binV (x i) = pre.length)
    (ht : x t = []) (hf : x f = []) (hR : x R = trs d0) (htp : x tmp = []) (hm : x tm = []) (hS : x S = s) (S0 : Nat) (he : e <= S0) (h1 : (x s1).length <= S0)
    (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= Found.Pnp843.costF [e] + 6 * Found.Pnp819.ones (x i) + (Found.Pnp1018.cRE S0 e d0 + 2) /\
      IRuns xs q N o x d y /\ y S = selR (Nat.beq e d0) (b :: s) s /\
      y R = trs d0 /\ binV (y i) = pre.length + lenF [e] /\ y t = [] /\ y f = [] /\ y tmp = [] /\ y tm = [] /\
      y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r f = false -> Nat.beq r R = false ->
        Nat.beq r tmp = false -> Nat.beq r tm = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r S = false -> y r = x r := by
  have fr1 : forall r, Nat.beq r f = false -> Fresh (fun _ => f) r [e].length := fun r hr _ _ => hr
  obtain ⟨N1, y1, bN1, R1, i1, t1, c1, k1⟩ := fieldsR_run xs q k i t I.it rest [e] (fun _ => f) o pre x h.fr
    (fr1 i I.if') (fr1 t I.tf) (fun m m' hm _ hl => by
      cases m with
      | zero => exact absurd hl (Nat.not_lt_zero _)
      | succ m => exact absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero _)) hk hx ht
  have yf : y1 f = trs e := by
    have := c1 0 (Nat.succ_pos 0)
    rw [this, hf, Found.Pnp785.app_nil']; rfl
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r f = false -> y1 r = x r :=
    fun r ri rt rf => k1 r ri rt (fr1 r rf)
  obtain ⟨N2, y, bN2, R2, yS, yR, yfe, ytp, ytm, y1', y2', yk⟩ := Found.Pnp1019.pusheff_runB xs q (o + 17 * 1) f R tmp tm s1 s2 yes no S d b
    h.pe D E e d0 s y1 yf
    (by rw [kk R (beq_symm _ _ I.iR) (beq_symm _ _ I.tR) (beq_symm _ _ D.fR)]; exact hR)
    (by rw [kk tmp (beq_symm _ _ I.itm) (beq_symm _ _ I.ttm) (beq_symm _ _ D.ft)]; exact htp)
    (by rw [kk tm (beq_symm _ _ I.im) (beq_symm _ _ I.tm') (beq_symm _ _ D.fm)]; exact hm)
    (by rw [kk S (beq_symm _ _ I.iS) (beq_symm _ _ I.tS) E.sf]; exact hS) S0 he
    (by rw [kk s1 (beq_symm _ _ I.i1) (beq_symm _ _ I.t1) (beq_symm _ _ D.f1)]; exact h1)
    (by rw [kk s2 (beq_symm _ _ I.i2) (beq_symm _ _ I.t2) (beq_symm _ _ D.f2)]; exact h2)
  refine ⟨N1 + N2, y, Nat.add_le_add (Nat.le_trans (Nat.le_add_right N1 _) bN1) bN2, iruns_seq xs q N1 N2 o (o + 17 * 1) d x y1 y R1 R2, yS, yR, ?_, ?_, yfe, ytp, ytm, y1', y2', ?_⟩
  · rw [yk i I.if' I.iR I.itm I.im I.i1 I.i2 I.iS]; exact i1
  · rw [yk t I.tf I.tR I.ttm I.tm' I.t1 I.t2 I.tS]; exact t1
  · intro r ri rt rf rR rtp rm r1 r2 rS
    rw [yk r rf rR rtp rm r1 r2 rS]
    exact kk r ri rt rf

end Found.Pnp1021

#print axioms Found.Pnp1021.pushstep_runB
