/-
  T330 piece 2296. found/Pnp2296 -- the nondeterministic time hierarchy with quasi-polynomial certificates
  (M5 route (b), step 2: the hierarchy closed).

  InNQPw L: L has a polynomial-time verifier (InPrm) with a certificate bound b below a quasi-polynomial
  qpC c' a' (n + 1); the verifier runs within a polynomial of |x| + qpC, so the class lies in nondeterministic
  quasi-polynomial time. The diagonal language Ldq A c a accepts z when some w with |w| <= qpC c a (|z| + 1) makes
  vFq (Pnp2294) accept enc z w; it is in InNQPw. Suppose a register program V decides V' within pe e <= pe A steps
  and Ldq x holds exactly when some w with |w| <= qpC c a |x| has V' (enc x w). With the code d = encP V the chain of
  Pnp268 runs from z_0 to z_(2^K), K = qpC c a |z_0| + 1: the simulation case (Pnp2295.vFq_sim, the clock covers V
  because the capped bound agrees with qpC on short certificates, qcap_iff) gives Ldq z_n <-> Ldq z_(n+1), and the
  search case (vFq_end, the cap is inactive once n >= 2^K) gives Ldq z_(2^K) <-> not Ldq z_0. So for every time
  polynomial A and every quasi-polynomial certificate bound qpC c a, some language of InNQPw has no such verifier.
    * InNQPw, Ldq, ldq_in, acc_eqq, bq_big, sim_stepq, end_stepq, chainq, contraq, nqp_hierarchy.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2295
import found.Pnp268

namespace Found.Pnp2296

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM InPrm outBit)
open Found.Pnp76 (upTo upTo_true upTo_of)
open Found.Pnp238 (encP)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp263 (accF wU acc_val)
open Found.Pnp264 (lt_or_le2)
open Found.Pnp265 (t3 bfV bf_yes bf_sound)
open Found.Pnp266 (zc len_zc_succ)
open Found.Pnp268 (bf_two)
open Found.Pnp2292 (qpC)
open Found.Pnp2294 (bqX KXq clk vFq cf_vFq)
open Found.Pnp2295 (qcap_iff Kq z0X_val kxq_big vFq_sim vFq_end)

/-- Nondeterministic quasi-polynomial time with a polynomial-time verifier and quasi-polynomial certificates. -/
def InNQPw (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun b : Nat -> Nat => Exists fun c' : Nat => Exists fun a' : Nat =>
    InPrm V /\ (forall n, b n <= qpC c' a' (n + 1)) /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= b x.length /\ V (enc x w) = true

section
variable (A : PE) (c a : Nat)

/-- The diagonal language. -/
def Ldq (z : List Bool) : Bool := upTo (fun w => outBit (vFq A c a (enc z w))) (qpC c a (z.length + 1))

theorem ldq_in : InNQPw (Ldq A c a) :=
  Exists.intro (fun x => outBit (vFq A c a x)) (Exists.intro (fun n => qpC c a (n + 1))
    (Exists.intro c (Exists.intro a (And.intro
      (Found.Pnp262.inP_of_comp (vFq A c a) (Found.Pnp260.comp_of_cfT (vFq A c a) (cf_vFq A c a)))
      (And.intro (fun _ => Nat.le_refl _)
        (fun z => Iff.intro
          (fun h => upTo_true (fun w => outBit (vFq A c a (enc z w))) (qpC c a (z.length + 1)) h)
          (fun h => match h with
            | Exists.intro w hw =>
              upTo_of (fun w => outBit (vFq A c a (enc z w))) w hw.2 (qpC c a (z.length + 1)) hw.1)))))))

section
variable (V : List Ins) (e : PE) (V' : List Bool -> Bool)
  (he : forall n, pe e n <= pe A n) (hD : DecRM V e V')

include he hD in
/-- The clock clk y x covers V on enc y w when |w| is within the capped bound. -/
theorem acc_eqq (y x w : List Bool) (hw : w.length <= bqX c a y x) :
    outBit (accF (wU (clk A c a y x) (encP V) (enc y w))) = V' (enc y w) := by
  have ⟨N, yy, hN, hr, hin, hout⟩ := hD (enc y w)
  have hl : (enc y w).length <= y.length + y.length + 2 + bqX c a y x := by
    rw [Found.Owf140.enc_len]
    exact Nat.add_le_add_left hw _
  have ht : N <= clk A c a y x := Nat.le_trans hN (Nat.le_trans (he _) (pe_mono _ _ hl A))
  rw [acc_val V (enc y w) _ N yy hr hin ht]
  exact hout

end

theorem bq_big (d w : List Bool) (n : Nat) (h : pow2 (Kq c a d) <= n) :
    bqX c a (zc d 0) (enc (zc d n) w) = qpC c a (zc d 0).length := by
  have k := kxq_big c a d w n h
  have k' : bqX c a (Found.Pnp267.z0X (enc (zc d n) w)) (enc (zc d n) w) + 1 = qpC c a (zc d 0).length + 1 := k
  rw [z0X_val] at k'
  exact Nat.succ.inj k'

theorem w_le (y w : List Bool) : w.length <= (enc y w).length := by
  rw [Found.Owf140.enc_len]
  exact Nat.le_add_left _ _

section
variable (V : List Ins) (e : PE) (V' : List Bool -> Bool)
  (he : forall n, pe e n <= pe A n) (hD : DecRM V e V')
  (hL : forall x, Ldq A c a x = true <-> Exists fun w : List Bool => w.length <= qpC c a x.length /\ V' (enc x w) = true)

include he hD hL in
theorem sim_stepq (n : Nat) (h : n < pow2 (Kq c a (encP V))) :
    Ldq A c a (zc (encP V) n) = true <-> Ldq A c a (zc (encP V) (n + 1)) = true := by
  let d := encP V
  let y := zc d (n + 1)
  refine Iff.intro (fun hz => ?_) (fun hy => ?_)
  · have ⟨w, _, hw⟩ := upTo_true _ _ hz
    have hv : outBit (vFq A c a (enc (zc d n) w)) = true := hw
    rw [vFq_sim A c a d n w h] at hv
    cases lt_or_le2 (bqX c a y (enc (zc d n) w)) w.length with
    | inl hgt =>
      rw [sel_gt _ _ _ _ hgt] at hv
      cases hv
    | inr hle =>
      rw [sel_le _ _ _ _ hle, acc_eqq A c a V e V' he hD y (enc (zc d n) w) w hle] at hv
      have hq : w.length <= qpC c a y.length :=
        (qcap_iff c a y.length (enc (zc d n) w).length w.length (w_le _ w)).mp hle
      exact (hL y).mpr (Exists.intro w (And.intro hq hv))
  · have ⟨w, hle, hw⟩ := (hL y).mp hy
    have hle' : w.length <= bqX c a y (enc (zc d n) w) :=
      (qcap_iff c a y.length (enc (zc d n) w).length w.length (w_le _ w)).mpr hle
    refine upTo_of _ w ?_ _ (by rw [<- len_zc_succ]; exact hle)
    show outBit (vFq A c a (enc (zc d n) w)) = true
    rw [vFq_sim A c a d n w h, sel_le _ _ _ _ hle', acc_eqq A c a V e V' he hD y (enc (zc d n) w) w hle']
    exact hw

include he hD hL in
theorem end_stepq (n : Nat) (h : pow2 (Kq c a (encP V)) <= n) :
    Ldq A c a (zc (encP V) n) = true <-> Not (Ldq A c a (zc (encP V) 0) = true) := by
  let d := encP V
  let z0 := zc d 0
  have hyes : forall w, Ldq A c a z0 = true ->
      bfV (t3 (tr (clk A c a z0 (enc (zc d n) w))) d z0) (Kq c a d) (pow2 (Kq c a d)) = tr 1 := fun w h0 => by
    have ⟨w', hle, hw⟩ := (hL z0).mp h0
    have hle' : w'.length <= bqX c a z0 (enc (zc d n) w) := by
      rw [bq_big c a d w n h]; exact hle
    refine bf_yes _ d z0 (Kq c a d) w' (Nat.succ_le_succ hle) ?_
    rw [acc_eqq A c a V e V' he hD z0 (enc (zc d n) w) w' hle']
    exact hw
  have hsnd : forall w, bfV (t3 (tr (clk A c a z0 (enc (zc d n) w))) d z0) (Kq c a d) (pow2 (Kq c a d)) = tr 1 ->
      Ldq A c a z0 = true := fun w h1 => by
    have ⟨w', hle, hw⟩ := bf_sound _ d z0 (Kq c a d) (Nat.succ_le_succ (Nat.zero_le _)) h1
    have hle1 : w'.length <= qpC c a z0.length := Nat.le_of_succ_le_succ hle
    have hle' : w'.length <= bqX c a z0 (enc (zc d n) w) := by
      rw [bq_big c a d w n h]; exact hle1
    rw [acc_eqq A c a V e V' he hD z0 (enc (zc d n) w) w' hle'] at hw
    exact (hL z0).mpr (Exists.intro w' (And.intro hle1 hw))
  refine Iff.intro (fun hz h0 => ?_) (fun hn => ?_)
  · have ⟨w, _, hw⟩ := upTo_true _ _ hz
    have hv : outBit (vFq A c a (enc (zc d n) w)) = true := hw
    rw [vFq_end A c a d n w h] at hv
    have e1 := hyes w h0
    have e2 : (bfV (t3 (tr (clk A c a (zc d 0) (enc (zc d n) w))) d (zc d 0)) (Kq c a d) (pow2 (Kq c a d))).length = 1 := by
      rw [e1]
      rfl
    rw [e2, sel_le _ _ 1 1 (Nat.le_refl 1)] at hv
    cases hv
  · refine upTo_of _ [] ?_ _ (Nat.zero_le _)
    show outBit (vFq A c a (enc (zc d n) [])) = true
    rw [vFq_end A c a d n [] h]
    cases bf_two (t3 (tr (clk A c a z0 (enc (zc d n) []))) d z0) (Kq c a d) (pow2 (Kq c a d)) with
    | inl h1 => exact absurd (hsnd [] h1) hn
    | inr h1 =>
      have e2 : (bfV (t3 (tr (clk A c a (zc d 0) (enc (zc d n) []))) d (zc d 0)) (Kq c a d) (pow2 (Kq c a d))).length = 0 := by
        rw [h1]
        rfl
      rw [e2, sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
      rfl

include he hD hL in
theorem chainq : forall (j n : Nat), n + j = pow2 (Kq c a (encP V)) ->
    (Ldq A c a (zc (encP V) n) = true <-> Ldq A c a (zc (encP V) (pow2 (Kq c a (encP V)))) = true)
  | 0, n, h => by
    have e : n = pow2 (Kq c a (encP V)) := h
    rw [e]
  | j + 1, n, h => by
    have h' : (n + 1) + j = pow2 (Kq c a (encP V)) := by rw [Found.Owf255.add_succ_r n j]; exact h
    have hlt : n < pow2 (Kq c a (encP V)) := by
      rw [<- h]
      exact Nat.succ_le_succ (Nat.le_add_right n j)
    exact (sim_stepq A c a V e V' he hD hL n hlt).trans (chainq j (n + 1) h')

include he hD hL in
theorem contraq : False := by
  have h1 := chainq A c a V e V' he hD hL (pow2 (Kq c a (encP V))) 0 (Nat.zero_add _)
  have h2 := end_stepq A c a V e V' he hD hL (pow2 (Kq c a (encP V))) (Nat.le_refl _)
  have h := h1.trans h2
  have np : Not (Ldq A c a (zc (encP V) 0) = true) := fun hp => h.mp hp hp
  exact np (h.mpr np)

end

/-- The nondeterministic hierarchy with quasi-polynomial certificates: the diagonal language is in InNQPw and has
no verifier within time A and certificate bound qpC c a. -/
theorem nqp_hierarchy : InNQPw (Ldq A c a) /\
    forall (V : List Ins) (e : PE) (V' : List Bool -> Bool), (forall n, pe e n <= pe A n) -> DecRM V e V' ->
      (forall x, Ldq A c a x = true <-> Exists fun w : List Bool => w.length <= qpC c a x.length /\ V' (enc x w) = true) ->
      False :=
  And.intro (ldq_in A c a) (fun V e V' he hD hL => contraq A c a V e V' he hD hL)

end

end Found.Pnp2296
#print axioms Found.Pnp2296.InNQPw
#print axioms Found.Pnp2296.Ldq
#print axioms Found.Pnp2296.ldq_in
#print axioms Found.Pnp2296.acc_eqq
#print axioms Found.Pnp2296.bq_big
#print axioms Found.Pnp2296.w_le
#print axioms Found.Pnp2296.sim_stepq
#print axioms Found.Pnp2296.end_stepq
#print axioms Found.Pnp2296.chainq
#print axioms Found.Pnp2296.contraq
#print axioms Found.Pnp2296.nqp_hierarchy
