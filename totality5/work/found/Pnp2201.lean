/-
  T330 piece 2201. found/Pnp2201 -- the nondeterministic time hierarchy needs the verifier only on
  finitely many explicit inputs (4th cell: the easy-witness split is then a finite search, with no
  unbounded search over inputs).

  The proof of Pnp268.ntime_hierarchy uses the claim "Ld A B x holds exactly when some short w has
  V' (enc x w)" only at the inputs zc (encP V) n for n <= 2^K, K = Kc B (encP V). The same chain, run with
  that claim on these inputs alone, gives the contradiction (sim_stepB, end_stepB, chainB, contraB,
  hier_fin).
    * sim_stepB, end_stepB, chainB, contraB, hier_fin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp268

namespace Found.Pnp2201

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
open Found.Pnp268 (bD Ld acc_eq bf_two bD_succ)

section
variable (A B : PE) (V : List Ins) (e : PE) (V' : List Bool -> Bool)
  (he : forall n, pe e n <= pe A n) (hD : DecRM V e V')
  (hLb : forall n, n <= pow2 (Kc B (encP V)) ->
    (Ld A B (zc (encP V) n) = true <-> Exists fun w : List Bool =>
      w.length <= pe B (zc (encP V) n).length /\ V' (enc (zc (encP V) n) w) = true))

include he hD hLb in
theorem sim_stepB (n : Nat) (h : n < pow2 (Kc B (encP V))) :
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
      exact (hLb (n + 1) h).mpr (Exists.intro w (And.intro hle hv))
  · have ⟨w, hle, hw⟩ := (hLb (n + 1) h).mp hy
    refine upTo_of _ w ?_ _ (by rw [bD_succ]; exact hle)
    show outBit (vF A B (enc (zc c n) w)) = true
    rw [vF_sim A B c n w h, sel_le _ _ _ _ hle, acc_eq A B V e V' he hD y w hle]
    exact hw

include he hD hLb in
theorem end_stepB (n : Nat) (h : pow2 (Kc B (encP V)) <= n) :
    Ld A B (zc (encP V) n) = true <-> Not (Ld A B (zc (encP V) 0) = true) := by
  let c := encP V
  let z0 := zc c 0
  let bf := bfV (t3 (tr (pe (A' A B) z0.length)) c z0) (Kc B c) (pow2 (Kc B c))
  have hyes : Ld A B z0 = true -> bf = tr 1 := fun h0 => by
    have ⟨w, hle, hw⟩ := (hLb 0 (Nat.zero_le _)).mp h0
    refine bf_yes _ c z0 (Kc B c) w (Nat.succ_le_succ hle) ?_
    rw [acc_eq A B V e V' he hD z0 w hle]
    exact hw
  have hsnd : bf = tr 1 -> Ld A B z0 = true := fun h1 => by
    have ⟨w, hle, hw⟩ := bf_sound _ c z0 (Kc B c) (Nat.succ_le_succ (Nat.zero_le _)) h1
    have hle' : w.length <= pe B z0.length := Nat.le_of_succ_le_succ hle
    rw [acc_eq A B V e V' he hD z0 w hle'] at hw
    exact (hLb 0 (Nat.zero_le _)).mpr (Exists.intro w (And.intro hle' hw))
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

include he hD hLb in
theorem chainB : forall (j n : Nat), n + j = pow2 (Kc B (encP V)) ->
    (Ld A B (zc (encP V) n) = true <-> Ld A B (zc (encP V) (pow2 (Kc B (encP V)))) = true)
  | 0, n, h => by
    have e : n = pow2 (Kc B (encP V)) := h
    rw [e]
  | j + 1, n, h => by
    have h' : (n + 1) + j = pow2 (Kc B (encP V)) := by rw [Found.Owf255.add_succ_r n j]; exact h
    have hlt : n < pow2 (Kc B (encP V)) := by
      rw [<- h]
      exact Nat.succ_le_succ (Nat.le_add_right n j)
    exact (sim_stepB A B V e V' he hD hLb n hlt).trans (chainB j (n + 1) h')

include he hD hLb in
theorem contraB : False := by
  have h1 := chainB A B V e V' he hD hLb (pow2 (Kc B (encP V))) 0 (Nat.zero_add _)
  have h2 := end_stepB A B V e V' he hD hLb (pow2 (Kc B (encP V))) (Nat.le_refl _)
  have h := h1.trans h2
  have np : Not (Ld A B (zc (encP V) 0) = true) := fun hp => h.mp hp hp
  exact np (h.mpr np)
end

/-- The hierarchy with the claim on the explicit inputs only. -/
theorem hier_fin (A B : PE) (V : List Ins) (e : PE) (V' : List Bool -> Bool)
    (he : forall n, pe e n <= pe A n) (hD : DecRM V e V')
    (hLb : forall n, n <= pow2 (Kc B (encP V)) ->
      (Ld A B (zc (encP V) n) = true <-> Exists fun w : List Bool =>
        w.length <= pe B (zc (encP V) n).length /\ V' (enc (zc (encP V) n) w) = true)) : False :=
  contraB A B V e V' he hD hLb

end Found.Pnp2201
#print axioms Found.Pnp2201.sim_stepB
#print axioms Found.Pnp2201.end_stepB
#print axioms Found.Pnp2201.chainB
#print axioms Found.Pnp2201.contraB
#print axioms Found.Pnp2201.hier_fin
