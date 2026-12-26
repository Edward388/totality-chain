/-
  T330 piece 2961. found/Pnp2961 -- cell 3, step C3-7 (s2e-7): the capped OR of restrictions on the padded input.
  The cap tr n of window 4's model distributes over the OR of restrictions: tr n (orRest k f) is the OR of the
  tr n (rs k a f) (trL_map), so its code is true :: false :: true :: the concatenated member codes of Pnp2960 and a
  closing false (trOr_code). On v = padF u (enc (tr n) (enc (tr k) (encA f []))) with 2^k (2k + 2) <= 2^|u| (PO3), the
  stage map orO3 strips the padding, computes the list code of allBits k, concatenates the capped member codes
  (Pnp2960.cf_mapO3) and adds the header and the closing false. It is CompF on PO3 (cf_orO3), its value is the code of
  tr n (orRest k f) (orO3_val), and with Pnp2950.padK_comp that code is computed from
  enc u (enc (tr n) (enc (tr k) (encA f []))) with fuel exponential in |u| only (trRest_run).
    * trL_map, trOr_code, PO3, cf_wOf3, po3_w, mOf3, cf_mOf3, mOf3_pad, lc3, cf_lc3, arg3, cf_arg3, cf_mapA3, orO3,
      cf_orO3, orO3_val, trRest_run.
  CIC dependence: none.
-/
import found.Pnp2960
import found.Pnp2953
namespace Found.Pnp2961
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA encAL)
open Found.Pnp614 (cList)
open Found.Pnp1001 (mapR RM)
open Found.Pnp2950 (padF padF_len)
open Found.Pnp2952 (BO c_le)
open Found.Pnp2953 (wOf wOf_pad enc_le1)
open Found.Pnp2960 (DP3 CC3 hO3 cf_mapO3 mapO3_val hO3_len)

theorem trL_map (n : Nat) (g : List Bool -> AF) : forall xs : List (List Bool),
    LibAccModelTr.trL n (LibAccRestrict.toAFL (LibAccFqRounds.mapL g xs)) =
      LibAccRestrict.toAFL (LibAccFqRounds.mapL (fun a => LibAccModelTr.tr n (g a)) xs)
  | [] => rfl
  | x :: xs => by
    show Found.Pnp815.AFL.cons (LibAccModelTr.tr n (g x)) (LibAccModelTr.trL n (LibAccRestrict.toAFL (LibAccFqRounds.mapL g xs))) = _
    rw [trL_map n g xs]
    rfl

/-- **The code of the capped OR of restrictions.** -/
theorem trOr_code (n k : Nat) (f : AF) :
    encA (LibAccModelTr.tr n (LibAccRestrict.orRest k f)) [] = true :: false :: true ::
      (Found.Pnp1001.catM (fun a => true :: encA (LibAccModelTr.tr n (LibAccRestrict.rs k a f)) []) (Found.Pnp8.allBits k) ++ [false]) := by
  show true :: false :: true :: encAL (LibAccModelTr.trL n (LibAccRestrict.toAFL (LibAccFqRounds.mapL
    (fun a => LibAccRestrict.rs k a f) (LibAccRestrict.allBits k)))) [] = _
  rw [trL_map, Found.Pnp2951.toAFL_code, Found.Pnp2951.bits_eq]

/-- the padded inputs of the capped stage. -/
def PO3 (v : List Bool) : Prop := Exists fun u => Exists fun n : Nat => Exists fun k : Nat => Exists fun f : AF =>
  v = padF u (enc (tr n) (enc (tr k) (encA f []))) /\ pow2 k * (k + k + 2) <= pow2 u.length

theorem cf_wOf3 : CompF PO3 wOf :=
  Found.Owf275.cf_dp2 PO3 _ _ (Found.Pnp2445.cf_succ _ (Found.Pnp2445.cf_leadOf _ (cf_id PO3))) (cf_id PO3)
    (fun v => lead v + 1) (fun _ _ => rfl)

theorem po3_w (v : List Bool) (h : PO3 v) : Exists fun n : Nat => Exists fun k : Nat => Exists fun f : AF =>
    wOf v = enc (tr n) (enc (tr k) (encA f [])) := by
  have ⟨u, n, k, f, e, _⟩ := h
  rw [e, wOf_pad]
  exact ⟨n, k, f, rfl⟩

def mOf3 (v : List Bool) : Nat := (fE (sE (wOf v))).length

theorem cf_mOf3 : CompF PO3 (fun v => tr (mOf3 v)) := by
  have cS : CompF PO3 (fun v => sE (wOf v)) := cf_comp PO3 IsE wOf sE cf_wOf3 cf_drop (fun v h => by
    have ⟨n, k, f, e⟩ := po3_w v h
    rw [e]
    exact ⟨_, _, rfl⟩)
  exact cf_lenOf PO3 _ (cf_comp PO3 IsE (fun v => sE (wOf v)) fE cS cf_fst (fun v h => by
    have ⟨n, k, f, e⟩ := po3_w v h
    rw [e, sE_enc]
    exact ⟨_, _, rfl⟩))

theorem mOf3_pad (u : List Bool) (n k : Nat) (f : AF) : mOf3 (padF u (enc (tr n) (enc (tr k) (encA f [])))) = k := by
  show (fE (sE (wOf (padF u (enc (tr n) (enc (tr k) (encA f []))))))).length = k
  rw [wOf_pad, sE_enc, fE_enc, Found.Owf147.tr_len]

def lc3 (v : List Bool) : List Bool := cList (fun x => x) (Found.Pnp8.allBits (mOf3 v))

theorem cf_lc3 : CompF PO3 lc3 := Found.Pnp998.cf_allC PO3 mOf3 cf_mOf3 .x (fun v h => by
  have ⟨u, n, k, f, e, hb⟩ := h
  rw [e, mOf3_pad]
  show pow2 k * (k + k + 2) <= (padF u (enc (tr n) (enc (tr k) (encA f [])))).length
  rw [padF_len]
  exact Nat.le_trans hb (Nat.le_add_right _ _))

def arg3 (v : List Bool) : List Bool := enc (wOf v) (enc (lc3 v) [])

theorem cf_arg3 : CompF PO3 arg3 := cf_cons2 PO3 _ _ cf_wOf3 (cf_cons2 PO3 _ _ cf_lc3 (cf_nil PO3))

theorem cf_mapA3 : CompF PO3 (fun v => mapR hO3 [] (arg3 v)) :=
  cf_comp PO3 (RM DP3 CC3 hO3 BO) arg3 (mapR hO3 []) cf_arg3 cf_mapO3 (fun v h => by
    have ⟨u, n, k, f, e, _⟩ := h
    have hw : wOf v = enc (tr n) (enc (tr k) (encA f [])) := by rw [e, wOf_pad]
    refine ⟨wOf v, Found.Pnp8.allBits (mOf3 v), rfl, ⟨n, k, f, hw⟩, fun x _ => by rw [hw]; exact ⟨x, n, k, _, rfl⟩,
      fun x _ => ?_⟩
    rw [hw]
    refine Nat.le_trans (hO3_len x (encA f []) n k) ?_
    show 4 * (encA f []).length + 1 <= 4 * (arg3 v).length + 1
    refine Nat.succ_le_succ (Nat.mul_le_mul_left 4 ?_)
    show (encA f []).length <= (enc (wOf v) (enc (lc3 v) [])).length
    rw [hw]
    exact Nat.le_trans (c_le k _) (Nat.le_trans (c_le n _) (enc_le1 _ _)))

def orO3 (v : List Bool) : List Bool := true :: false :: true :: (mapR hO3 [] (arg3 v) ++ [false])

/-- **The capped stage on the padded input is computed.** -/
theorem cf_orO3 : CompF PO3 orO3 :=
  cf_ext PO3 _ orO3 (cf_app2 PO3 _ _ (cf_const PO3 [true, false, true]) (cf_app2 PO3 _ _ cf_mapA3 (cf_const PO3 [false])))
    (fun _ _ => rfl)

/-- **Its value: the code of tr n (orRest k f).** -/
theorem orO3_val (u : List Bool) (n k : Nat) (f : AF) :
    orO3 (padF u (enc (tr n) (enc (tr k) (encA f [])))) = encA (LibAccModelTr.tr n (LibAccRestrict.orRest k f)) [] := by
  have h1 : arg3 (padF u (enc (tr n) (enc (tr k) (encA f [])))) =
      enc (enc (tr n) (enc (tr k) (encA f []))) (enc (cList (fun x => x) (Found.Pnp8.allBits k)) []) := by
    unfold arg3 lc3
    rw [wOf_pad, mOf3_pad]
  rw [trOr_code]
  show true :: false :: true :: (mapR hO3 [] (arg3 (padF u (enc (tr n) (enc (tr k) (encA f []))))) ++ [false]) = _
  rw [h1, mapO3_val]

/-- **tr n (orRest k f) from the field-padded input, with fuel exponential in |u| only.** -/
theorem trRest_run : Exists fun Fs : List (List Found.Pnp20.Ins) => Exists fun cf : PE =>
    forall (u : List Bool) (n k : Nat) (f : AF), pow2 k * (k + k + 2) <= pow2 u.length -> forall t : Nat,
      (13 * pow2 u.length + 8 * u.length + 6 * (enc (tr n) (enc (tr k) (encA f []))).length + 8) +
        pe cf (padF u (enc (tr n) (enc (tr k) (encA f [])))).length <= t ->
      Found.Owf125.frun Fs t (enc u (enc (tr n) (enc (tr k) (encA f [])))) =
        some (encA (LibAccModelTr.tr n (LibAccRestrict.orRest k f)) []) :=
  match Found.Pnp2950.padK_comp PO3 orO3 cf_orO3 with
  | ⟨Fs, cf, H⟩ => ⟨Fs, cf, fun u n k f hb t ht =>
      (H u (enc (tr n) (enc (tr k) (encA f []))) ⟨u, n, k, f, rfl, hb⟩ t ht).trans (congrArg some (orO3_val u n k f))⟩

end Found.Pnp2961

#print axioms Found.Pnp2961.trL_map
#print axioms Found.Pnp2961.trOr_code
#print axioms Found.Pnp2961.cf_wOf3
#print axioms Found.Pnp2961.po3_w
#print axioms Found.Pnp2961.cf_mOf3
#print axioms Found.Pnp2961.mOf3_pad
#print axioms Found.Pnp2961.cf_lc3
#print axioms Found.Pnp2961.cf_arg3
#print axioms Found.Pnp2961.cf_mapA3
#print axioms Found.Pnp2961.cf_orO3
#print axioms Found.Pnp2961.orO3_val
#print axioms Found.Pnp2961.trRest_run
