/-
  T330 piece 2953. found/Pnp2953 -- cell 3, step C3-7 (s2d-5): orRest on the padded input.
  On v = padF u (enc (tr k) (encA f [])) with 2^k (2k + 2) <= 2^|u| (the domain PO), the stage map orO strips the
  padding (wOf, by lead_pad and dp_pad), computes the list code of allBits k (Pnp998.cf_allC, its length fits in |v|),
  concatenates the member codes (Pnp2952.cf_mapO, each at most 4 |v| + 1 bits) and adds the OR header and the closing
  false. It is CompF on PO (cf_orO) and its value is the code of orRest k f (orO_val). With Pnp2950.padK_comp, the code
  of orRest k f is computed from enc u (enc (tr k) (encA f [])) with fuel exponential in |u| only.
    * PO, lead_pad, dp_pad, wOf, wOf_pad, cf_wOf, mOf, cf_mOf, lc, cf_lc, arg, cf_arg, enc_le1, orO, cf_orO, orO_val, orRest_run.
  CIC dependence: none.
-/
import found.Pnp2952
import found.Pnp2950
import found.Pnp998
namespace Found.Pnp2953
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id IsE fE sE fE_enc sE_enc cf_fst)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2 cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp614 (cList)
open Found.Pnp1001 (mapR RM)
open Found.Pnp2950 (padF padF_len)
open Found.Pnp2952 (DP CC hO BO cf_mapO mapO_val)

/-- the padded inputs of the orRest stage. -/
def PO (v : List Bool) : Prop := Exists fun u => Exists fun k : Nat => Exists fun f : AF =>
  v = padF u (enc (tr k) (encA f [])) /\ pow2 k * (k + k + 2) <= pow2 u.length

theorem lead_pad (w : List Bool) : forall P : Nat, lead (tr P ++ false :: w) = P
  | 0 => rfl
  | P + 1 => congrArg Nat.succ (lead_pad w P)

theorem dp_pad (w : List Bool) : forall P : Nat, dp (P + 1) (tr P ++ false :: w) = w
  | 0 => Found.Pnp2437.dp0 w
  | P + 1 => dp_pad w P

def wOf (v : List Bool) : List Bool := dp (lead v + 1) v

theorem wOf_pad (u w : List Bool) : wOf (padF u w) = w := by
  show dp (lead (tr (pow2 u.length) ++ false :: w) + 1) (tr (pow2 u.length) ++ false :: w) = w
  rw [lead_pad]
  exact dp_pad w _

theorem cf_wOf : CompF PO wOf :=
  Found.Owf275.cf_dp2 PO _ _ (Found.Pnp2445.cf_succ _ (Found.Pnp2445.cf_leadOf _ (cf_id PO))) (cf_id PO)
    (fun v => lead v + 1) (fun _ _ => rfl)

theorem po_w (v : List Bool) (h : PO v) : Exists fun k : Nat => Exists fun f : AF => wOf v = enc (tr k) (encA f []) := by
  have ⟨u, k, f, e, _⟩ := h
  rw [e, wOf_pad]
  exact ⟨k, f, rfl⟩

def mOf (v : List Bool) : Nat := (fE (wOf v)).length

theorem cf_mOf : CompF PO (fun v => tr (mOf v)) :=
  cf_lenOf PO _ (cf_comp PO IsE wOf fE cf_wOf cf_fst (fun v h => by
    have ⟨k, f, e⟩ := po_w v h
    rw [e]
    exact ⟨_, _, rfl⟩))

theorem mOf_pad (u : List Bool) (k : Nat) (f : AF) : mOf (padF u (enc (tr k) (encA f []))) = k := by
  show (fE (wOf (padF u (enc (tr k) (encA f []))))).length = k
  rw [wOf_pad, fE_enc, Found.Owf147.tr_len]

def lc (v : List Bool) : List Bool := cList (fun x => x) (Found.Pnp8.allBits (mOf v))

theorem cf_lc : CompF PO lc := Found.Pnp998.cf_allC PO mOf cf_mOf .x (fun v h => by
  have ⟨u, k, f, e, hb⟩ := h
  rw [e, mOf_pad]
  show pow2 k * (k + k + 2) <= (padF u (enc (tr k) (encA f []))).length
  rw [padF_len]
  exact Nat.le_trans hb (Nat.le_add_right _ _))

def arg (v : List Bool) : List Bool := enc (wOf v) (enc (lc v) [])

theorem cf_arg : CompF PO arg := cf_cons2 PO _ _ cf_wOf (cf_cons2 PO _ _ cf_lc (cf_nil PO))

theorem ee (A B : Nat) : A + A + 2 + B = A + (A + 2 + B) := by lib_nat

theorem enc_le1 (x y : List Bool) : x.length <= (enc x y).length := by
  rw [Found.Owf140.enc_len]
  exact Found.Pnp2446.le_of_add _ _ _ (ee _ _).symm

theorem cf_mapA : CompF PO (fun v => mapR hO [] (arg v)) :=
  cf_comp PO (RM DP CC hO BO) arg (mapR hO []) cf_arg cf_mapO (fun v h => by
    have ⟨u, k, f, e, _⟩ := h
    have hw : wOf v = enc (tr k) (encA f []) := by rw [e, wOf_pad]
    refine ⟨wOf v, Found.Pnp8.allBits (mOf v), rfl, ⟨k, f, hw⟩, fun x _ => by rw [hw]; exact ⟨x, k, _, rfl⟩,
      fun x _ => ?_⟩
    rw [hw]
    refine Nat.le_trans (Found.Pnp2952.hO_len x (encA f []) k) ?_
    show 4 * (encA f []).length + 1 <= 4 * (arg v).length + 1
    refine Nat.succ_le_succ (Nat.mul_le_mul_left 4 ?_)
    show (encA f []).length <= (enc (wOf v) (enc (lc v) [])).length
    rw [hw]
    exact Nat.le_trans (Found.Pnp2952.c_le k _) (enc_le1 _ _))

def orO (v : List Bool) : List Bool := true :: false :: true :: (mapR hO [] (arg v) ++ [false])

/-- **The orRest stage on the padded input is computed.** -/
theorem cf_orO : CompF PO orO :=
  cf_ext PO _ orO (cf_app2 PO _ _ (cf_const PO [true, false, true]) (cf_app2 PO _ _ cf_mapA (cf_const PO [false])))
    (fun _ _ => rfl)

/-- **Its value: the code of orRest k f.** -/
theorem orO_val (u : List Bool) (k : Nat) (f : AF) :
    orO (padF u (enc (tr k) (encA f []))) = encA (LibAccRestrict.orRest k f) [] := by
  rw [Found.Pnp2951.orRest_code]
  show true :: false :: true :: (mapR hO [] (enc (wOf (padF u (enc (tr k) (encA f []))))
    (enc (cList (fun x => x) (Found.Pnp8.allBits (mOf (padF u (enc (tr k) (encA f [])))))) [])) ++ [false]) = _
  rw [wOf_pad, mOf_pad, mapO_val]

/-- **orRest from the field-padded input, with fuel exponential in |u| only.** -/
theorem orRest_run : Exists fun Fs : List (List Found.Pnp20.Ins) => Exists fun cf : PE =>
    forall (u : List Bool) (k : Nat) (f : AF), pow2 k * (k + k + 2) <= pow2 u.length -> forall t : Nat,
      (13 * pow2 u.length + 8 * u.length + 6 * (enc (tr k) (encA f [])).length + 8) +
        pe cf (padF u (enc (tr k) (encA f []))).length <= t ->
      Found.Owf125.frun Fs t (enc u (enc (tr k) (encA f []))) = some (encA (LibAccRestrict.orRest k f) []) :=
  match Found.Pnp2950.padK_comp PO orO cf_orO with
  | ⟨Fs, cf, H⟩ => ⟨Fs, cf, fun u k f hb t ht =>
      (H u (enc (tr k) (encA f [])) ⟨u, k, f, rfl, hb⟩ t ht).trans (congrArg some (orO_val u k f))⟩

end Found.Pnp2953

#print axioms Found.Pnp2953.lead_pad
#print axioms Found.Pnp2953.dp_pad
#print axioms Found.Pnp2953.wOf_pad
#print axioms Found.Pnp2953.cf_wOf
#print axioms Found.Pnp2953.po_w
#print axioms Found.Pnp2953.cf_mOf
#print axioms Found.Pnp2953.mOf_pad
#print axioms Found.Pnp2953.cf_lc
#print axioms Found.Pnp2953.cf_arg
#print axioms Found.Pnp2953.ee
#print axioms Found.Pnp2953.enc_le1
#print axioms Found.Pnp2953.cf_mapA
#print axioms Found.Pnp2953.cf_orO
#print axioms Found.Pnp2953.orO_val
#print axioms Found.Pnp2953.orRest_run
