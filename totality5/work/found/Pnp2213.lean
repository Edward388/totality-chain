/-
  T330 piece 2213. found/Pnp2213 -- the or of two verifiers as one computed map (4th cell, attack (ra):
  the or-verifier of Pnp2206 decided by a program).

  orVc V1 V2 z reads the witness's first bit b (hd1 z = tk 1 (sET z)) and outputs
  tk [b = true] (V1 (enc x w')) ++ tk [b = false] (V2 (enc x w')), x = fET z, w' = dp 1 (sET z); the
  first bit of the output is the first bit of V1 or V2 (orVc_t, orVc_f) and false on the empty witness
  (orVc_nil), so outBit . orVc is Pnp2206.orV of the two first-bit verifiers (orVc_orV). If V1 and V2 are
  computed, orVc V1 V2 is computed (cf_orVc).
    * ob_tf, ob_ft, ob_ff, hd1, orVc, orVc_t, orVc_f, orVc_nil, orVc_orV, cf_orVc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2206
import found.Pnp2210

namespace Found.Pnp2213

set_option autoImplicit false

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL)
open Found.Owf4 (outBit)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf305 (bitv)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp2206 (orV orV_t orV_f orV_nil)

theorem ob_tf (Y1 Y2 : List Bool) : outBit (tk 1 Y1 ++ tk 0 Y2) = outBit Y1 :=
  match Y1, Y2 with
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, _ :: _ => rfl

theorem ob_ft (Y1 Y2 : List Bool) : outBit (tk 0 Y1 ++ tk 1 Y2) = outBit Y2 :=
  match Y1, Y2 with
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, _ :: _ => rfl

theorem ob_ff (Y1 Y2 : List Bool) : outBit (tk 0 Y1 ++ tk 0 Y2) = false :=
  match Y1, Y2 with
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, _ :: _ => rfl

/-- The witness's first bit, as a list of length at most one. -/
def hd1 (z : List Bool) : List Bool := tk 1 (sET z)

/-- The or-verifier as one map. -/
def orVc (V1 V2 : List Bool -> List Bool) (z : List Bool) : List Bool :=
  tk (bitv (beqL (hd1 z) (tr 1))) (V1 (enc (fET z) (dp 1 (sET z)))) ++
  tk (bitv (beqL (hd1 z) [false])) (V2 (enc (fET z) (dp 1 (sET z))))

theorem orVc_t (V1 V2 : List Bool -> List Bool) (x w : List Bool) :
    outBit (orVc V1 V2 (enc x (true :: w))) = outBit (V1 (enc x w)) := by
  unfold orVc hd1
  rw [sET_enc, fET_enc]
  show outBit (tk (bitv (beqL (true :: tk 0 w) [true])) (V1 (enc x (dp 0 w))) ++
    tk (bitv (beqL (true :: tk 0 w) [false])) (V2 (enc x (dp 0 w)))) = _
  rw [Found.Owf307.tk0, Found.Pnp265.dp0]
  exact ob_tf _ _

theorem orVc_f (V1 V2 : List Bool -> List Bool) (x w : List Bool) :
    outBit (orVc V1 V2 (enc x (false :: w))) = outBit (V2 (enc x w)) := by
  unfold orVc hd1
  rw [sET_enc, fET_enc]
  show outBit (tk (bitv (beqL (false :: tk 0 w) [true])) (V1 (enc x (dp 0 w))) ++
    tk (bitv (beqL (false :: tk 0 w) [false])) (V2 (enc x (dp 0 w)))) = _
  rw [Found.Owf307.tk0, Found.Pnp265.dp0]
  exact ob_ft _ _

theorem orVc_nil (V1 V2 : List Bool -> List Bool) (x : List Bool) :
    outBit (orVc V1 V2 (enc x [])) = false := by
  unfold orVc hd1
  rw [sET_enc, fET_enc]
  exact ob_ff _ _

/-- The first bit of orVc is the or-verifier of the two first-bit verifiers, on every encoded pair. -/
theorem orVc_orV (V1 V2 : List Bool -> List Bool) (x w : List Bool) :
    outBit (orVc V1 V2 (enc x w)) = orV (fun z => outBit (V1 z)) (fun z => outBit (V2 z)) (enc x w) :=
  match w with
  | [] => by rw [orVc_nil, orV_nil]
  | true :: w' => by rw [orVc_t, orV_t]
  | false :: w' => by rw [orVc_f, orV_f]

theorem cf_orVc (V1 V2 : List Bool -> List Bool) (c1 : CompF (fun _ => True) V1) (c2 : CompF (fun _ => True) V2) :
    CompF (fun _ => True) (orVc V1 V2) := by
  have cH : CompF (fun _ => True) hd1 := cf_tk2 _ (fun _ => tr 1) sET (cf_one _) cf_sET (fun _ => 1) (fun _ _ => rfl)
  have cT : CompF (fun _ => True) (fun z => tr (bitv (beqL (hd1 z) (tr 1)))) :=
    Found.Owf310.cf_eq2 _ hd1 (fun _ => tr 1) cH (cf_one _)
  have cF : CompF (fun _ => True) (fun z => tr (bitv (beqL (hd1 z) [false]))) :=
    Found.Owf310.cf_eq2 _ hd1 (fun _ => [false]) cH (Found.Pnp266.cf_false _)
  have cW : CompF (fun _ => True) (fun z => dp 1 (sET z)) :=
    cf_dp2 _ (fun _ => tr 1) sET (cf_one _) cf_sET (fun _ => 1) (fun _ _ => rfl)
  have cP : CompF (fun _ => True) (fun z => enc (fET z) (dp 1 (sET z))) := cf_cons2 _ _ _ cf_fET cW
  have cV1 : CompF (fun _ => True) (fun z => V1 (enc (fET z) (dp 1 (sET z)))) :=
    cf_comp _ (fun _ => True) _ V1 cP c1 (fun _ _ => True.intro)
  have cV2 : CompF (fun _ => True) (fun z => V2 (enc (fET z) (dp 1 (sET z)))) :=
    cf_comp _ (fun _ => True) _ V2 cP c2 (fun _ _ => True.intro)
  exact cf_app2 _ _ _
    (cf_tk2 _ _ _ cT cV1 (fun z => bitv (beqL (hd1 z) (tr 1))) (fun _ _ => rfl))
    (cf_tk2 _ _ _ cF cV2 (fun z => bitv (beqL (hd1 z) [false])) (fun _ _ => rfl))

end Found.Pnp2213

#print axioms Found.Pnp2213.ob_tf
#print axioms Found.Pnp2213.ob_ft
#print axioms Found.Pnp2213.ob_ff
#print axioms Found.Pnp2213.hd1
#print axioms Found.Pnp2213.orVc
#print axioms Found.Pnp2213.orVc_t
#print axioms Found.Pnp2213.orVc_f
#print axioms Found.Pnp2213.orVc_nil
#print axioms Found.Pnp2213.orVc_orV
#print axioms Found.Pnp2213.cf_orVc
