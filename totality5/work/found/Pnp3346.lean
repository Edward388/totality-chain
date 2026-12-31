/-
  T330 piece 3346. found/Pnp3346 -- H67 route (i), MagU piece U3c-6d-3d4: the guarded seed search on the layout.
  Plugging the round count jlZ (Pnp3341), the layout programs (Pnp3344) and the layout size bounds (Pnp3345) into
  find_goodSeedC (Pnp3337) leaves only: NPinP, the program Pt with its specification, the program rz, programs for
  1^(nx x), 1^(Lx x) and Tx, and the size hypotheses |Tx x|, nx x, Lx x <= |x|, and a guarded default point d.
  SZ nx Lx Tx rz d is then one program (find_all, first part) that, on every input x whose table Tx x has no small consistent
  circuit (the hypotheses of layout_exJ), returns a seed of length mL x that passes the guard and the goodness test
  (find_layout).
    * GZ, SZ, find_all, find_layout.
  CIC dependence: none.
-/
import found.Pnp3337
import found.Pnp3341
import found.Pnp3344
import found.Pnp3345
namespace Found.Pnp3346
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF sE)
open Found.Pnp3078 (c0S)
open Found.Pnp3108 (ptL)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)
open Found.Pnp3309 (pZ)
open Found.Pnp3305 (Gd)
open Found.Pnp3318 (gZB)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp3341 (jlZ jfZ)
open Found.Pnp3339 (nZ LZ AzL AdzL wzL wdzL azL KzL TzL mzL hzL mL)

section
variable (nx Lx : List Bool -> Nat) (Tx : List Bool -> List Bool) (rz : List Bool -> List Bool)

/-- the goodness test on the layout. -/
def GZ : List Bool -> Bool :=
  gZB jlZ (AzL nx Lx) (AdzL nx Lx) (wzL Lx) (wdzL Lx) (azL nx Lx) (KzL Lx) sE (TzL Tx) (nZ nx) (LZ Lx) (fun _ => 42)
    (hzL nx Lx) rz (mzL nx)

/-- the seed search on the layout. -/
def SZ (d : List Bool) : List Bool -> List Bool :=
  Found.Pnp3254.findS (Gd (pZ (TzL Tx) (mzL nx)) (GZ nx Lx Tx rz) d) (mL nx Lx)

theorem find_all (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (cr : CompF Found.Pnp267.T rz)
    (cn : CompF Found.Pnp267.T (fun x => tr (nx x))) (cL : CompF Found.Pnp267.T (fun x => tr (Lx x)))
    (cT : CompF Found.Pnp267.T Tx) (hTx : forall x, (Tx x).length <= x.length)
    (hn : forall x, nx x <= x.length) (hL : forall x, Lx x <= x.length)
    (d : List Bool) (hd : pow2 (mzL nx d) = (TzL Tx d).length) :
    CompF Found.Pnp267.T (SZ nx Lx Tx rz d) /\
    forall x, (Exists fun s : List Bool => s.length = mL nx Lx x /\ pZ (TzL Tx) (mzL nx) (enc x s) = true /\
        GZ nx Lx Tx rz (enc x s) = true) ->
      (SZ nx Lx Tx rz d x).length = mL nx Lx x /\ pZ (TzL Tx) (mzL nx) (enc x (SZ nx Lx Tx rz d x)) = true /\
      GZ nx Lx Tx rz (enc x (SZ nx Lx Tx rz d x)) = true :=
  Found.Pnp3337.find_goodSeedC hpN Pt Bh2 hB2 cPt hPt jfZ jlZ Found.Pnp3344.cf_jRZ (fun _ _ => rfl)
    (.add (.mul (.c 42) .x) (.c 1)) (fun z _ => Found.Pnp3341.jl_bound z) Found.Pnp3341.jl_pos
    (fun z => tr (AzL nx Lx z)) (fun z => tr (AdzL nx Lx z)) (fun z => tr (wzL Lx z)) (fun z => tr (wdzL Lx z))
    (fun z => tr (azL nx Lx z)) sE (AzL nx Lx) (AdzL nx Lx) (wzL Lx) (wdzL Lx) (azL nx Lx) (KzL Lx)
    (Found.Pnp3344.cf_Az nx Lx cn cL) (Found.Pnp3344.cf_Adz nx Lx cn cL) (Found.Pnp3344.cf_wz Lx cL)
    (Found.Pnp3344.cf_wdz Lx cL) (Found.Pnp3344.cf_az nx Lx cn cL) (Found.Pnp3344.cf_Kz1 Lx cL) Found.Pnp2966.csE
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (TzL Tx) (Found.Pnp3344.cf_Tz Tx cT)
    (nZ nx) (LZ Lx) (fun _ => 42) (hzL nx Lx) (Found.Pnp3344.cf_nZ nx cn) (Found.Pnp3344.cf_LZ Lx cL)
    (Found.Pnp3343.cfk Found.Pnp267.T 42) (Found.Pnp3344.cf_hz nx Lx cn cL)
    rz cr (mzL nx) (Found.Pnp3344.cf_mz nx cn) (.mul .x (.add (.add .x .x) (.c 2)))
    (Found.Pnp3345.hbm_g nx Tx hTx) (Found.Pnp3344.cf_Tzl Tx cT) (Found.Pnp3344.cf_Tzl1 Tx cT)
    (.add .x (.c 1)) (Found.Pnp3345.hP_g Tx hTx)
    (fun z _ => Found.Pnp3345.cut_lez z _) (fun z _ => Found.Pnp3345.cut_lez z _) (fun z _ => Found.Pnp3345.cut_lez z _)
    (fun z _ => Found.Pnp3345.cut_lez z _) (fun z _ => Found.Pnp3345.cut_lez z _)
    (Found.Pnp3345.bK_g nx Lx Tx hTx) (fun z _ => Found.Pnp3341.len_sE z)
    d hd (mL nx Lx) (Found.Pnp3343.cf_mL Found.Pnp267.T nx Lx cn cL) Found.Pnp3345.BmL
    (Found.Pnp3345.hm_g nx Lx hn hL) (Found.Pnp3345.hmx_g nx Lx hn hL)

/-- **on every input whose table has no small consistent circuit, the search returns a good seed.** -/
theorem find_layout (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (cr : CompF Found.Pnp267.T rz)
    (cn : CompF Found.Pnp267.T (fun x => tr (nx x))) (cL : CompF Found.Pnp267.T (fun x => tr (Lx x)))
    (cT : CompF Found.Pnp267.T Tx) (hTx : forall x, (Tx x).length <= x.length)
    (hn : forall x, nx x <= x.length) (hL : forall x, Lx x <= x.length)
    (d : List Bool) (hd : pow2 (mzL nx d) = (TzL Tx d).length)
    (x : List Bool) (n L : Nat) (hnx : nx x = n) (hLx : Lx x = L)
    (hT : pow2 (n + 1) = (Tx x).length)
    (hno : forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length ->
      C.length ≤ 3 + (n + 1 + n) * L + 3 * (n + 1) * (n + 1 + n) ->
      Exists fun y => List.Mem y (allBits (n + 1)) /\ rdW (runN y C) o ≠ Found.Pnp3127.nthD (Tx x) (Found.Owf295.val y)) :
    (SZ nx Lx Tx rz d x).length = mL nx Lx x /\ pZ (TzL Tx) (mzL nx) (enc x (SZ nx Lx Tx rz d x)) = true /\
      GZ nx Lx Tx rz (enc x (SZ nx Lx Tx rz d x)) = true :=
  (find_all nx Lx Tx rz hpN Pt Bh2 hB2 cPt hPt cr cn cL cT hTx hn hL d hd).2 x
    (Found.Pnp3341.layout_exJ nx Lx Tx n L x hnx hLx rz hT hno)
end

end Found.Pnp3346

#print axioms Found.Pnp3346.find_all
#print axioms Found.Pnp3346.find_layout
