/-
  T330 piece 268. found/Pnp268 -- the nondeterministic time hierarchy for register machines
  (route V2e; an auxiliary result: it relativizes and does not bear on the main chain).

  The diagonal language Ld A B accepts z when some certificate w with |w| <= B(|z| + 1) makes
  the verifier vF A B (Pnp267) accept enc z w; it is in NP_RM. Suppose a register program V
  decides V' within pe e <= pe A steps and Ld A B x holds exactly when some w with |w| <= B(|x|)
  has V' (enc x w). Put c = encP V and K = B(|z_0|) + 1. For n < 2^K the simulation case gives
  Ld z_n <-> Ld z_{n+1} (the clock A' covers V on every enc z_{n+1} w with |w| <= B(|z_{n+1}|));
  at n = 2^K the search case gives Ld z_{2^K} <-> not Ld z_0. The chain from 0 to 2^K
  contradicts itself, so no such V exists: for every pair (A, B) some language of NP_RM has no
  verifier with time A and certificate bound B.
    * bD, Ld, ld_inNP, two_mul', acc_eq, bf_two, sim_step, end_step, chain, ntime_hierarchy;
    * np_no_fixed_pair.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp267

namespace Found.Pnp268

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM InPrm InNPrm outBit)
open Found.Pnp76 (upTo upTo_true upTo_of)
open Found.Pnp238 (encP)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp263 (accF wU acc_val)
open Found.Pnp264 (lt_or_le2)
open Found.Pnp265 (t3 bfV bf_yes bf_sound cntV)
open Found.Pnp266 (zc len_zc_succ)
open Found.Pnp267 (A' vF cf_vF Kc vF_sim vF_end)

section
variable (A B : PE)

/-- The certificate bound of the diagonal language: B (x + 1). -/
def bD : PE := comp B (.add .x (.c 1))

/-- The diagonal language. -/
def Ld (z : List Bool) : Bool := upTo (fun w => outBit (vF A B (enc z w))) (pe (bD B) z.length)

theorem ld_inNP : InNPrm (Ld A B) :=
  Exists.intro (fun x => outBit (vF A B x)) (Exists.intro (bD B) (And.intro
    (Found.Pnp262.inP_of_comp (vF A B) (Found.Pnp260.comp_of_cfT (vF A B) (cf_vF A B)))
    (fun z => Iff.intro
      (fun h => upTo_true (fun w => outBit (vF A B (enc z w))) (pe (bD B) z.length) h)
      (fun h => match h with
        | Exists.intro w hw =>
          upTo_of (fun w => outBit (vF A B (enc z w))) w hw.2 (pe (bD B) z.length) hw.1))))

theorem two_mul' : forall n : Nat, 2 * n = n + n
  | 0 => rfl
  | n + 1 => by
    have e : n + 1 + n = n + n + 1 := Nat.succ_add n n
    show 2 * n + 2 = (n + 1 + n) + 1
    rw [two_mul' n, e]

section
variable (V : List Ins) (e : PE) (V' : List Bool -> Bool)
  (he : forall n, pe e n <= pe A n) (hD : DecRM V e V')

include he hD in
/-- With the clock A' the acceptance bit is V' on every short certificate. -/
theorem acc_eq (y w : List Bool) (hw : w.length <= pe B y.length) :
    outBit (accF (wU (pe (A' A B) y.length) (encP V) (enc y w))) = V' (enc y w) := by
  have ⟨N, yy, hN, hr, hin, hout⟩ := hD (enc y w)
  have hl : (enc y w).length <= 2 * y.length + 2 + pe B y.length := by
    rw [Found.Owf140.enc_len, two_mul']
    exact Nat.add_le_add_left hw _
  have ht : N <= pe (A' A B) y.length := by
    rw [A', pe_comp]
    exact Nat.le_trans hN (Nat.le_trans (he _) (pe_mono _ _ hl A))
  rw [acc_val V (enc y w) _ N yy hr hin ht]
  exact hout

end

theorem bf_two (z0 : List Bool) (K D : Nat) : bfV z0 K D = tr 1 \/ bfV z0 K D = [] := by
  unfold bfV
  cases lt_or_le2 D ((cntV z0 K D).length + 1) with
  | inl h => exact Or.inr (sel_gt _ _ _ _ h)
  | inr h => exact Or.inl (sel_le _ _ _ _ h)

section
variable (V : List Ins) (e : PE) (V' : List Bool -> Bool)
  (he : forall n, pe e n <= pe A n) (hD : DecRM V e V')
  (hL : forall x, Ld A B x = true <-> Exists fun w : List Bool => w.length <= pe B x.length /\ V' (enc x w) = true)

theorem bD_succ (c : List Bool) (n : Nat) : pe (bD B) (zc c n).length = pe B (zc c (n + 1)).length := by
  rw [bD, pe_comp, len_zc_succ]
  rfl

include he hD hL in
theorem sim_step (n : Nat) (h : n < pow2 (Kc B (encP V))) :
    Ld A B (zc (encP V) n) = true <-> Ld A B (zc (encP V) (n + 1)) = true := by
  let c := encP V
  let y := zc c (n + 1)
  refine Iff.intro (fun hz => ?_) (fun hy => ?_)
  · have ⟨w, _, hw⟩ := upTo_true _ _ hz
    have hv : outBit (vF A B (enc (zc c n) w)) = true := hw
    rw [vF_sim A B c n w h] at hv
    cases lt_or_le2 (pe B y.length) w.length with
    | inl hgt =>
      rw [sel_gt _ _ _ _ hgt] at hv
      cases hv
    | inr hle =>
      rw [sel_le _ _ _ _ hle, acc_eq A B V e V' he hD y w hle] at hv
      exact (hL y).mpr (Exists.intro w (And.intro hle hv))
  · have ⟨w, hle, hw⟩ := (hL y).mp hy
    refine upTo_of _ w ?_ _ (by rw [bD_succ]; exact hle)
    show outBit (vF A B (enc (zc c n) w)) = true
    rw [vF_sim A B c n w h, sel_le _ _ _ _ hle, acc_eq A B V e V' he hD y w hle]
    exact hw

include he hD hL in
theorem end_step (n : Nat) (h : pow2 (Kc B (encP V)) <= n) :
    Ld A B (zc (encP V) n) = true <-> Not (Ld A B (zc (encP V) 0) = true) := by
  let c := encP V
  let z0 := zc c 0
  let bf := bfV (t3 (tr (pe (A' A B) z0.length)) c z0) (Kc B c) (pow2 (Kc B c))
  have hyes : Ld A B z0 = true -> bf = tr 1 := fun h0 => by
    have ⟨w, hle, hw⟩ := (hL z0).mp h0
    refine bf_yes _ c z0 (Kc B c) w (Nat.succ_le_succ hle) ?_
    rw [acc_eq A B V e V' he hD z0 w hle]
    exact hw
  have hsnd : bf = tr 1 -> Ld A B z0 = true := fun h1 => by
    have ⟨w, hle, hw⟩ := bf_sound _ c z0 (Kc B c) (Nat.succ_le_succ (Nat.zero_le _)) h1
    have hle' : w.length <= pe B z0.length := Nat.le_of_succ_le_succ hle
    rw [acc_eq A B V e V' he hD z0 w hle'] at hw
    exact (hL z0).mpr (Exists.intro w (And.intro hle' hw))
  refine Iff.intro (fun hz h0 => ?_) (fun hn => ?_)
  · have ⟨w, _, hw⟩ := upTo_true _ _ hz
    have hv : outBit (vF A B (enc (zc c n) w)) = true := hw
    rw [vF_end A B c n w h] at hv
    have e1 : bf = tr 1 := hyes h0
    have e2 : (bfV (t3 (tr (pe (A' A B) (zc c 0).length)) c (zc c 0)) (Kc B c) (pow2 (Kc B c))).length = 1 := by
      show bf.length = 1
      rw [e1]
      rfl
    rw [e2, sel_le _ _ 1 1 (Nat.le_refl 1)] at hv
    cases hv
  · refine upTo_of _ [] ?_ _ (Nat.zero_le _)
    show outBit (vF A B (enc (zc c n) [])) = true
    rw [vF_end A B c n [] h]
    cases bf_two (t3 (tr (pe (A' A B) z0.length)) c z0) (Kc B c) (pow2 (Kc B c)) with
    | inl h1 => exact absurd (hsnd h1) hn
    | inr h1 =>
      have h1' : bf = [] := h1
      have e2 : (bfV (t3 (tr (pe (A' A B) (zc c 0).length)) c (zc c 0)) (Kc B c) (pow2 (Kc B c))).length = 0 := by
        show bf.length = 0
        rw [h1']
        rfl
      rw [e2, sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
      rfl

include he hD hL in
theorem chain : forall (j n : Nat), n + j = pow2 (Kc B (encP V)) ->
    (Ld A B (zc (encP V) n) = true <-> Ld A B (zc (encP V) (pow2 (Kc B (encP V)))) = true)
  | 0, n, h => by
    have e : n = pow2 (Kc B (encP V)) := h
    rw [e]
  | j + 1, n, h => by
    have h' : (n + 1) + j = pow2 (Kc B (encP V)) := by rw [Found.Owf255.add_succ_r n j]; exact h
    have hlt : n < pow2 (Kc B (encP V)) := by
      rw [<- h]
      exact Nat.succ_le_succ (Nat.le_add_right n j)
    exact (sim_step A B V e V' he hD hL n hlt).trans (chain j (n + 1) h')

include he hD hL in
theorem contra : False := by
  have h1 := chain A B V e V' he hD hL (pow2 (Kc B (encP V))) 0 (Nat.zero_add _)
  have h2 := end_step A B V e V' he hD hL (pow2 (Kc B (encP V))) (Nat.le_refl _)
  have h := h1.trans h2
  have np : Not (Ld A B (zc (encP V) 0) = true) := fun hp => h.mp hp hp
  exact np (h.mpr np)

end

/-- The nondeterministic time hierarchy for register machines: the diagonal language is in
NP_RM and has no verifier within time A and certificate bound B. -/
theorem ntime_hierarchy : InNPrm (Ld A B) /\
    forall (V : List Ins) (e : PE) (V' : List Bool -> Bool), (forall n, pe e n <= pe A n) -> DecRM V e V' ->
      (forall x, Ld A B x = true <-> Exists fun w : List Bool => w.length <= pe B x.length /\ V' (enc x w) = true) ->
      False :=
  And.intro (ld_inNP A B) (fun V e V' he hD hL => contra A B V e V' he hD hL)

end

/-- No single pair of polynomials (time, certificate length) captures NP_RM. -/
theorem np_no_fixed_pair (A B : PE) :
    Exists fun L : List Bool -> Bool => InNPrm L /\
      Not (Exists fun V : List Ins => Exists fun e : PE => Exists fun V' : List Bool -> Bool =>
        (forall n, pe e n <= pe A n) /\ DecRM V e V' /\
        forall x, L x = true <-> Exists fun w : List Bool => w.length <= pe B x.length /\ V' (enc x w) = true) :=
  Exists.intro (Ld A B) (And.intro (ntime_hierarchy A B).1 (fun h =>
    match h with
    | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
      (ntime_hierarchy A B).2 V e V' hV.1 hV.2.1 hV.2.2))

end Found.Pnp268

#print axioms Found.Pnp268.ld_inNP
#print axioms Found.Pnp268.two_mul'
#print axioms Found.Pnp268.acc_eq
#print axioms Found.Pnp268.bf_two
#print axioms Found.Pnp268.bD_succ
#print axioms Found.Pnp268.sim_step
#print axioms Found.Pnp268.end_step
#print axioms Found.Pnp268.chain
#print axioms Found.Pnp268.contra
#print axioms Found.Pnp268.ntime_hierarchy
#print axioms Found.Pnp268.np_no_fixed_pair
