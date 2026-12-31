/-
  T330 piece 3344. found/Pnp3344 -- H67 route (i), MagU piece U3c-6d-3d2: the layout functions as programs.
  The cut value cut z v = |tk |tl z| (1^v)| is one program whenever 1^v is (cf_cut). The layout parameters of
  Pnp3339 read n and L from the first part of z (nZ, LZ), so when 1^(nx x), 1^(Lx x) and Tx are computed, every
  layout function find_goodSeedC (Pnp3337) asks a program for is one: the cut sizes AzL, AdzL, wzL, wdzL, azL and KzL + 1,
  the table TzL with its length and length + 1, the parameters mzL and hzL, and the round count on RZ.
    * cf_J, cf_HH, cf_KK, cf_cut, cf_nZ, cf_LZ, cf_Az, cf_Adz, cf_wz, cf_wdz, cf_az, cf_Kz1, cf_Tz, cf_Tzl, cf_Tzl1,
      cf_mz, cf_hz, cf_jRZ.
  CIC dependence: none.
-/
import found.Pnp3341
import found.Pnp3343
import found.Owf275
import found.Pnp3271
namespace Found.Pnp3344
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp3335 (pJ pHH pKK)
open Found.Owf219 (CompF cf_comp cf_ext fE)
open Found.Owf9 (tl)
open Found.Owf37 (tk)
open Found.Pnp3339 (cut vA nZ LZ AzL AdzL wzL wdzL azL KzL TzL mzL hzL)
open Found.Pnp3343 (cfm cfk cfa)

abbrev T : List Bool -> Prop := Found.Pnp267.T

theorem cf_J (L : List Bool -> Nat) (cL : CompF T (fun z => tr (L z))) : CompF T (fun z => tr (pJ (L z))) :=
  cfm T L (fun _ => 42) cL (cfk T 42)

theorem cf_HH (n L : List Bool -> Nat) (cn : CompF T (fun z => tr (n z))) (cL : CompF T (fun z => tr (L z))) :
    CompF T (fun z => tr (pHH (n z) (L z))) :=
  cfa T _ (fun _ => 1) (cfm T _ _ (cfa T _ (fun _ => 3) cn (cfk T 3)) (cfa T _ (fun _ => 1) (cf_J L cL) (cfk T 1))) (cfk T 1)

theorem cf_KK (n L : List Bool -> Nat) (cn : CompF T (fun z => tr (n z))) (cL : CompF T (fun z => tr (L z))) :
    CompF T (fun z => tr (pKK (n z) (L z))) :=
  cfa T _ _ (cf_HH n L cn cL) (cfm T _ _ (cfa T _ (fun _ => 3) cn (cfk T 3)) (cfa T _ (fun _ => 1) (cf_J L cL) (cfk T 1)))

/-- **the cut value is one program.** -/
theorem cf_cut (V : List Bool -> Nat) (cV : CompF T (fun z => tr (V z))) : CompF T (fun z => tr (cut z (V z))) := by
  have c1 : CompF T (fun z => tr (tl z).length) :=
    cf_comp T T tl (fun w => tr w.length) (Found.Owf275.cf_tl2 T (fun z => z) (Found.Owf219.cf_id T))
      (Found.Owf222.cf_len T) (fun _ _ => trivial)
  have c2 : CompF T (fun z => tk (tl z).length (tr (V z))) :=
    Found.Owf275.cf_tk2 T _ (fun z => tr (V z)) c1 cV (fun z => (tl z).length) (fun _ _ => rfl)
  exact cf_comp T T _ (fun w => tr w.length) c2 (Found.Owf222.cf_len T) (fun _ _ => trivial)

section
variable (nx Lx : List Bool -> Nat) (cn : CompF T (fun x => tr (nx x))) (cL : CompF T (fun x => tr (Lx x)))

include cn in
theorem cf_nZ : CompF T (fun z => tr (nZ nx z)) := cf_comp T T fE (fun x => tr (nx x)) Found.Pnp2966.cfE cn (fun _ _ => trivial)

include cL in
theorem cf_LZ : CompF T (fun z => tr (LZ Lx z)) := cf_comp T T fE (fun x => tr (Lx x)) Found.Pnp2966.cfE cL (fun _ _ => trivial)

include cn cL

theorem cf_Az : CompF T (fun z => tr (AzL nx Lx z)) :=
  cf_cut _ (cfm T _ _ (cf_KK _ _ (cf_nZ nx cn) (cf_LZ Lx cL))
    (cfm T _ _ (cfa T _ (fun _ => 3) (cf_J _ (cf_LZ Lx cL)) (cfk T 3))
      (cfa T _ (fun _ => 2) (cfm T (fun _ => 42) _ (cfk T 42) (cf_LZ Lx cL)) (cfk T 2))))

theorem cf_Adz : CompF T (fun z => tr (AdzL nx Lx z)) :=
  cf_cut _ (cfm T _ _ (cf_KK _ _ (cf_nZ nx cn) (cf_LZ Lx cL))
    (cfa T _ (fun _ => 2) (cfm T (fun _ => 42) _ (cfk T 42) (cf_LZ Lx cL)) (cfk T 2)))

theorem cf_az : CompF T (fun z => tr (azL nx Lx z)) := cf_cut _ (cf_KK _ _ (cf_nZ nx cn) (cf_LZ Lx cL))

theorem cf_hz : CompF T (fun z => tr (hzL nx Lx z)) := cf_HH _ _ (cf_nZ nx cn) (cf_LZ Lx cL)

omit cn in
theorem cf_wz : CompF T (fun z => tr (wzL Lx z)) :=
  cf_cut _ (cfm T _ _ (cfa T _ (fun _ => 3) (cf_J _ (cf_LZ Lx cL)) (cfk T 3))
    (cfa T _ (fun _ => 2) (cfm T (fun _ => 42) _ (cfk T 42) (cf_LZ Lx cL)) (cfk T 2)))

omit cn in
theorem cf_wdz : CompF T (fun z => tr (wdzL Lx z)) :=
  cf_cut _ (cfa T _ (fun _ => 2) (cfm T (fun _ => 42) _ (cfk T 42) (cf_LZ Lx cL)) (cfk T 2))

omit cn in
theorem cf_Kz1 : CompF T (fun z => tr (KzL Lx z + 1)) :=
  cfa T _ (fun _ => 1) (cf_cut _ (cfa T _ (fun _ => 3) (cf_J _ (cf_LZ Lx cL)) (cfk T 3))) (cfk T 1)

omit cL in
theorem cf_mz : CompF T (fun z => tr (mzL nx z)) := cfa T _ (fun _ => 1) (cf_nZ nx cn) (cfk T 1)
end

section
variable (Tx : List Bool -> List Bool) (cT : CompF T Tx)
include cT

theorem cf_Tz : CompF T (TzL Tx) := cf_comp T T fE Tx Found.Pnp2966.cfE cT (fun _ _ => trivial)

theorem cf_Tzl : CompF T (fun z => tr (TzL Tx z).length) :=
  cf_comp T T (TzL Tx) (fun w => tr w.length) (cf_Tz Tx cT) (Found.Owf222.cf_len T) (fun _ _ => trivial)

theorem cf_Tzl1 : CompF T (fun z => tr ((TzL Tx z).length + 1)) := cfa T _ (fun _ => 1) (cf_Tzl Tx cT) (cfk T 1)
end

/-- the round count on the loop inputs. -/
theorem cf_jRZ : CompF Found.Pnp3271.RZ Found.Pnp3341.jfZ :=
  Found.Owf219.cf_mono T _ _ Found.Pnp3341.cf_jf (fun _ _ => trivial)

end Found.Pnp3344

#print axioms Found.Pnp3344.cf_J
#print axioms Found.Pnp3344.cf_HH
#print axioms Found.Pnp3344.cf_KK
#print axioms Found.Pnp3344.cf_cut
#print axioms Found.Pnp3344.cf_nZ
#print axioms Found.Pnp3344.cf_LZ
#print axioms Found.Pnp3344.cf_Az
#print axioms Found.Pnp3344.cf_Adz
#print axioms Found.Pnp3344.cf_az
#print axioms Found.Pnp3344.cf_hz
#print axioms Found.Pnp3344.cf_wz
#print axioms Found.Pnp3344.cf_wdz
#print axioms Found.Pnp3344.cf_Kz1
#print axioms Found.Pnp3344.cf_mz
#print axioms Found.Pnp3344.cf_Tz
#print axioms Found.Pnp3344.cf_Tzl
#print axioms Found.Pnp3344.cf_Tzl1
#print axioms Found.Pnp3344.cf_jRZ
