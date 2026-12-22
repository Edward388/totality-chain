/-
  T330 piece 2450. found/Pnp2450 -- the tagged union of three NP search languages is in NP_RM (M8, collapse step 3).

  vtx x w reads the two tag bits of x and runs V1, V2 or V3 on enc (dp 2 x) w (false on inputs shorter than two
  bits); Vt z = vtx (fET z) (wR z) is polynomial-time because the total projections fET, wR, the tag bits and the
  selector selE are (cf_Vt). np_tag: if V1, V2, V3 are polynomial-time and accept only witnesses of the right length,
  at most the input length, then tagU (srch V1 k1) (srch V2 k2) (srch V3 k3) is in NP_RM.
    * vtx, Vt, Vt_enc, sel_vt, cf_Vt, np_tag.
  CIC dependence: none.
-/
import found.Pnp2449
import found.Pnp2445
import found.Pnp266

namespace Found.Pnp2450

set_option autoImplicit false

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp1010 (BF cf_sel)
open Found.Pnp267 (T)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_leadOf cf_tkK cf_dpK)
open Found.Pnp2449 (srch srch_iff tagU)

section
variable (V1 V2 V3 : List Bool -> Bool)

def vtx : List Bool -> List Bool -> Bool
  | [], _ => false
  | [_], _ => false
  | false :: false :: r, w => V1 (enc r w)
  | false :: true :: r, w => V2 (enc r w)
  | true :: false :: r, w => V3 (enc r w)
  | true :: true :: r, w => V3 (enc r w)

def Vt (z : List Bool) : Bool := vtx V1 V2 V3 (fET z) (wR z)

theorem Vt_enc (x w : List Bool) : Vt V1 V2 V3 (enc x w) = vtx V1 V2 V3 x w := by
  unfold Vt
  rw [fET_enc, wR_enc]

/-- The selector form of vtx. -/
def selV (x w : List Bool) : List Bool :=
  selE [false] (selE (selE [V1 (enc (dp 2 x) w)] [V2 (enc (dp 2 x) w)] (lead (tk 1 (dp 1 x))) 0)
    [V3 (enc (dp 2 x) w)] (lead (tk 1 x)) 0) x.length 1

theorem sel_vt (x w : List Bool) : selV V1 V2 V3 x w = [vtx V1 V2 V3 x w] := by
  unfold selV
  match x with
  | [] => exact sel_le _ _ 0 1 (Nat.zero_le 1)
  | [b] => exact sel_le _ _ 1 1 (Nat.le_refl 1)
  | a :: b :: r =>
    rw [sel_gt _ _ (a :: b :: r).length 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)), Found.Pnp2444.dp2c,
      Found.Pnp2444.dp1c]
    cases a with
    | true =>
      rw [sel_gt _ _ (lead (tk 1 (true :: b :: r))) 0 (Nat.zero_lt_succ _)]
      cases b <;> rfl
    | false =>
      rw [sel_le _ _ (lead (tk 1 (false :: b :: r))) 0 (Nat.le_refl 0)]
      cases b with
      | true => exact sel_gt _ _ (lead (tk 1 (true :: r))) 0 (Nat.zero_lt_succ _)
      | false => exact sel_le _ _ (lead (tk 1 (false :: r))) 0 (Nat.le_refl 0)

theorem cf_Vt (h1 : BF T V1) (h2 : BF T V2) (h3 : BF T V3) : BF T (Vt V1 V2 V3) := by
  have cx : CompF T fET := cf_fET
  have cw : CompF T wR := cf_wR
  have cX : CompF T (fun z => enc (dp 2 (fET z)) (wR z)) := cf_cons2 T _ _ (cf_dpK 2 _ cx) cw
  have cB : forall V : List Bool -> Bool, BF T V -> CompF T (fun z => [V (enc (dp 2 (fET z)) (wR z))]) :=
    fun V hV => cf_comp T T _ (fun y => [V y]) cX hV (fun _ _ => True.intro)
  have s1 := cf_sel T _ _ _ (fun _ => 0) (cB V1 h1) (cB V2 h2) (cf_leadOf _ (cf_tkK 1 _ (cf_dpK 1 _ cx))) (cf_const T (tr 0))
  have s2 := cf_sel T _ _ _ (fun _ => 0) s1 (cB V3 h3) (cf_leadOf _ (cf_tkK 1 _ cx)) (cf_const T (tr 0))
  have s3 := cf_sel T _ _ _ (fun _ => 1) (cf_const T [false]) s2 (cf_lenOf T _ cx) (cf_const T (tr 1))
  exact cf_ext T _ _ s3 (fun z _ => (sel_vt V1 V2 V3 (fET z) (wR z)).symm)

theorem np_tag (k1 k2 k3 : List Bool -> Nat) (h1 : BF T V1) (h2 : BF T V2) (h3 : BF T V3)
    (hk1 : forall x w, V1 (enc x w) = true -> w.length = k1 x /\ w.length <= x.length)
    (hk2 : forall x w, V2 (enc x w) = true -> w.length = k2 x /\ w.length <= x.length)
    (hk3 : forall x w, V3 (enc x w) = true -> w.length = k3 x /\ w.length <= x.length) :
    Found.Owf4.InNPrm (tagU (srch V1 k1) (srch V2 k2) (srch V3 k3)) := by
  refine ⟨Vt V1 V2 V3, .x, Found.Pnp1062.inP_bf _ (cf_Vt V1 V2 V3 h1 h2 h3), fun x => ?_⟩
  have up : forall (r w : List Bool) (a b : Bool), w.length <= r.length -> w.length <= (a :: b :: r).length :=
    fun r w _ _ h => Nat.le_trans h (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  have gen : forall (V : List Bool -> Bool) (k : List Bool -> Nat)
      (hk : forall x w, V (enc x w) = true -> w.length = k x /\ w.length <= x.length) (a b : Bool) (r : List Bool)
      (hv : forall w, vtx V1 V2 V3 (a :: b :: r) w = V (enc r w)),
      srch V k r = true <-> Exists fun w : List Bool => w.length <= Found.Pnp3.pe .x (a :: b :: r).length /\
        Vt V1 V2 V3 (enc (a :: b :: r) w) = true := by
    intro V k hk a b r hv
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ⟨w, _, hw⟩ := (srch_iff V k r).1 h
      refine ⟨w, up r w a b (hk r w hw).2, ?_⟩
      rw [Vt_enc, hv]
      exact hw
    · have ⟨w, _, hw⟩ := h
      rw [Vt_enc, hv] at hw
      exact (srch_iff V k r).2 ⟨w, (hk r w hw).1, hw⟩
  match x with
  | [] => exact ⟨fun h => Bool.noConfusion h, fun ⟨w, _, hw⟩ => by rw [Vt_enc] at hw; exact Bool.noConfusion hw⟩
  | [b] => exact ⟨fun h => Bool.noConfusion h, fun ⟨w, _, hw⟩ => by rw [Vt_enc] at hw; exact Bool.noConfusion hw⟩
  | false :: false :: r => exact gen V1 k1 hk1 false false r (fun _ => rfl)
  | false :: true :: r => exact gen V2 k2 hk2 false true r (fun _ => rfl)
  | true :: false :: r => exact gen V3 k3 hk3 true false r (fun _ => rfl)
  | true :: true :: r => exact gen V3 k3 hk3 true true r (fun _ => rfl)

end

end Found.Pnp2450

#print axioms Found.Pnp2450.Vt_enc
#print axioms Found.Pnp2450.sel_vt
#print axioms Found.Pnp2450.cf_Vt
#print axioms Found.Pnp2450.np_tag
