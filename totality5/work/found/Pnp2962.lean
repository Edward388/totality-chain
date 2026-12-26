/-
  T330 piece 2962. found/Pnp2962 -- cell 3, step C3-7 (s2f-1): the decider's formula g = wrapA (tr n (orRest k f)).
  The stage map gO v = wrapC (orO3 v) composes the capped OR stage of Pnp2961 with the wrapA code map of Pnp2942. It is
  CompF on the padded inputs PO3 (cf_gO), its value on padF u (enc (tr n) (enc (tr k) (encA f []))) is the code of
  wrapA (tr n (orRest k f)), the formula window 4's decider reads (gO_val), and with Pnp2950.padK_comp that code is
  computed from enc u (enc (tr n) (enc (tr k) (encA f []))) with fuel exponential in |u| only (g_run).
    * gOf, gO, cf_gO, gO_val, g_run.
  CIC dependence: none.
-/
import found.Pnp2961
import found.Pnp2942
namespace Found.Pnp2962
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp2950 (padF)
open Found.Pnp2961 (PO3 orO3 cf_orO3 orO3_val)

/-- the formula window 4's decider reads. -/
def gOf (n k : Nat) (f : AF) : AF := LibAccModelTr.wrapA (LibAccModelTr.tr n (LibAccRestrict.orRest k f))

def gO (v : List Bool) : List Bool := Found.Pnp2942.wrapC (orO3 v)

theorem cf_gO : CompF PO3 gO :=
  cf_comp PO3 (fun _ => True) orO3 Found.Pnp2942.wrapC cf_orO3 (Found.Pnp2942.cf_wrapC _) (fun _ _ => True.intro)

/-- **Its value: the code of g.** -/
theorem gO_val (u : List Bool) (n k : Nat) (f : AF) :
    gO (padF u (enc (tr n) (enc (tr k) (encA f [])))) = encA (gOf n k f) [] := by
  show Found.Pnp2942.wrapC (orO3 (padF u (enc (tr n) (enc (tr k) (encA f []))))) = _
  rw [orO3_val]
  exact Found.Pnp2942.wrap_val _

/-- **g from the field-padded input, with fuel exponential in |u| only.** -/
theorem g_run : Exists fun Fs : List (List Found.Pnp20.Ins) => Exists fun cf : PE =>
    forall (u : List Bool) (n k : Nat) (f : AF), pow2 k * (k + k + 2) <= pow2 u.length -> forall t : Nat,
      (13 * pow2 u.length + 8 * u.length + 6 * (enc (tr n) (enc (tr k) (encA f []))).length + 8) +
        pe cf (padF u (enc (tr n) (enc (tr k) (encA f [])))).length <= t ->
      Found.Owf125.frun Fs t (enc u (enc (tr n) (enc (tr k) (encA f [])))) = some (encA (gOf n k f) []) :=
  match Found.Pnp2950.padK_comp PO3 gO cf_gO with
  | ⟨Fs, cf, H⟩ => ⟨Fs, cf, fun u n k f hb t ht =>
      (H u (enc (tr n) (enc (tr k) (encA f []))) ⟨u, n, k, f, rfl, hb⟩ t ht).trans (congrArg some (gO_val u n k f))⟩

end Found.Pnp2962

#print axioms Found.Pnp2962.cf_gO
#print axioms Found.Pnp2962.gO_val
#print axioms Found.Pnp2962.g_run
