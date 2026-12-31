/-
  T330 generated piece Sl3594 (gen_seedless.py from found/Pnp3594, seedless count of Pnp3613/Pnp3614). found/Sl3594 -- H67 route (i), step 8f-6p: one scan program and one final-query program for
  every input length.
  Under NPinP (a hypothesis, never an axiom) there are two closed programs FF and FO, fixed once, such that for every
  point length k, FF computes the scan step for the default point zs k and FO computes the final query for zs k on
  the scan states whose current point has length k (uniform_fin). These are exactly the programs the decider of
  Nc3570/Nc3571 takes for d = zs k, so the scan and query parts of the decider no longer depend on the input length.
    * cmp_scan, cmp_fin, uniform_fin.
  CIC dependence: none.
-/
import found.Sl3592
import found.Pnp3587
import found.Sn3565
import found.Pnp3614
namespace Found.Sl3594
set_option autoImplicit false
open Found.Pnp3 (PE)
open Found.Pnp20 (Ins)
open Found.Pnp3352 (CompRMD)
open Found.Sl3591 (ScanIn hFsZ)
open Found.Sl3592 (hOqZ)
open Found.Pnp625 (zs)

theorem cmp_scan (FF : List Ins) (e : PE) (c : CompRMD (fun _ => True) FF e hFsZ) (k : Nat) :
    CompRMD (ScanIn k) (Found.Pnp289.clampP FF.length FF) e (Found.Sl3557.hFs (zs k)) :=
  Found.Sl3591.comp_scanZ _ e (Found.Pnp3587.comp_clamp _ FF e hFsZ c) k

theorem cmp_fin (FO : List Ins) (e : PE) (c : CompRMD Found.Pnp267.T FO e hOqZ) (k : Nat) :
    CompRMD (ScanIn k) (Found.Pnp289.clampP FO.length FO) e (Found.Sn3565.hOq (zs k)) :=
  Found.Sl3592.comp_finZ _ e (Found.Pnp3587.comp_clamp _ FO e hOqZ c) k (fun _ _ => True.intro)

/-- **under NPinP one closed scan program and one closed final-query program serve every point length.** -/
theorem uniform_fin (hp : Found.Pnp3035.NPinP) :
    Exists fun FF : List Ins => Exists fun eF : PE => Exists fun FO : List Ins => Exists fun eO : PE =>
      Found.Pnp2367.closedB FF.length FF = true /\ Found.Pnp2367.closedB FO.length FO = true /\
      forall k : Nat, CompRMD (ScanIn k) FF eF (Found.Sl3557.hFs (zs k)) /\
        CompRMD (ScanIn k) FO eO (Found.Sn3565.hOq (zs k)) :=
  match Found.Pnp3352.rm_of_cf (fun _ => True) hFsZ Found.Sl3591.cf_hFsZ,
      Found.Pnp3352.rm_of_cf Found.Pnp267.T hOqZ (Found.Sl3592.cf_hOqZ hp) with
  | ⟨FF, eF, cF⟩, ⟨FO, eO, cO⟩ =>
    ⟨_, eF, _, eO, Found.Pnp3587.closed_clamp FF, Found.Pnp3587.closed_clamp FO,
      fun k => ⟨cmp_scan FF eF cF k, cmp_fin FO eO cO k⟩⟩

end Found.Sl3594

#print axioms Found.Sl3594.cmp_scan
#print axioms Found.Sl3594.cmp_fin
#print axioms Found.Sl3594.uniform_fin
