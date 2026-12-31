/-
  T330 piece 3309. found/Pnp3309 -- H67 route (i), MagU piece U3c-5e-6: the seed search over the loop's goodness test,
  guarded by the power-of-two test. When every part of the layout (table, parameters, seed bits) is one program on all
  inputs with its bounds, the round count is always positive and pZ z (Pnp3289: pow2 (mz z) = |Tz z|) is the guard,
  the goodness test gZ of Pnp3303 is a Boolean program on the guarded inputs, so under NPinP the search findS over the
  guarded test is one program and returns a seed passing both whenever one exists (find_goodSeed); a default input d
  with pow2 (mz d) = |Tz d| is the only other datum.
    * pZ, gZ, pZ_imp, find_goodSeed.
  CIC dependence: none.
-/
import found.Pnp3303
import found.Pnp3305
import found.Pnp3289
namespace Found.Pnp3309
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3067 (stepR)
open Found.Pnp3078 (c0S)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3166 (QF)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)
open Found.Pnp3265 (zI x0Z)
open Found.Pnp3271 (RZ)
open Found.Pnp3285 (seedsA seedsA_cl len_seedsA cf_seeds)
open Found.Pnp8 (allBits)
open Found.Pnp3303 (bf_goodSeeds)
open Found.Pnp1010 (BF)
open Found.Pnp2194 (pwC)
open Found.Pnp3305 (Gd)

/-- the guard: the table length is 2^(mz z). -/
def pZ (Tz : List Bool -> List Bool) (mz : List Bool -> Nat) (z : List Bool) : Bool :=
  Nat.beq (pwC ((Tz z).length + 1) (mz z)) (Tz z).length

/-- the goodness test of the loop with seeds cut from bits (the function of bf_goodSeeds). -/
def gZ (jl : List Bool -> Nat) (Az wz az Kz : List Bool -> Nat) (sf Tz : List Bool -> List Bool)
    (nz Lz lz hz : List Bool -> Nat) (rz : List Bool -> List Bool) (mz : List Bool -> Nat) (z : List Bool) : Bool :=
  Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ
    (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
      (jl (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsA (Az z) (wz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))))
      (x0Z (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsA (Az z) (wz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))))))

theorem pZ_imp (Tz : List Bool -> List Bool) (mz : List Bool -> Nat) (z : List Bool) (h : pZ Tz mz z = true) :
    pow2 (mz z) = (Tz z).length :=
  (Found.Pnp3289.isPow_iff (Tz z).length (mz z)).mp h

/-- **the guarded seed search over the goodness test is one program under NPinP and finds a good seed when one
exists.** -/
theorem find_goodSeed (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF RZ jf)
    (hjn : forall z, RZ z -> jf z = tr (jl z)) (PJ : PE) (hJ : forall z, RZ z -> jl z <= pe PJ z.length)
    (hj0 : forall y, 0 < jl y)
    (Af wf af sf : List Bool -> List Bool) (Az wz az Kz : List Bool -> Nat)
    (cA : CompF Found.Pnp267.T Af) (cw : CompF Found.Pnp267.T wf) (ca : CompF Found.Pnp267.T af)
    (cK : CompF Found.Pnp267.T (fun z => tr (Kz z + 1))) (cs : CompF Found.Pnp267.T sf)
    (hA : forall z, Af z = tr (Az z)) (hw : forall z, wf z = tr (wz z)) (ha : forall z, af z = tr (az z))
    (bA : forall z, Az z <= z.length) (bw : forall z, wz z <= z.length) (ba : forall z, az z <= z.length)
    (bK : forall z, Kz z + 1 <= z.length) (bs : forall z, (sf z).length <= z.length)
    (Tz : List Bool -> List Bool) (cT : CompF Found.Pnp267.T Tz)
    (nz Lz lz hz : List Bool -> Nat) (cn : CompF Found.Pnp267.T (fun z => tr (nz z))) (cL : CompF Found.Pnp267.T (fun z => tr (Lz z)))
    (cl : CompF Found.Pnp267.T (fun z => tr (lz z))) (ch : CompF Found.Pnp267.T (fun z => tr (hz z)))
    (rz : List Bool -> List Bool) (cr : CompF Found.Pnp267.T rz)
    (mz : List Bool -> Nat) (cmz : CompF Found.Pnp267.T (fun z => tr (mz z))) (Bm : PE)
    (hbm : forall z, pow2 (mz z) = (Tz z).length -> pow2 (mz z) * (mz z + mz z + 2) <= pe Bm z.length)
    (cTl : CompF Found.Pnp267.T (fun z => tr (Tz z).length)) (cTl1 : CompF Found.Pnp267.T (fun z => tr ((Tz z).length + 1)))
    (P : PE) (hP : forall z, (Tz z).length + 1 <= pe P z.length)
    (d : List Bool) (hd : pow2 (mz d) = (Tz d).length)
    (m : List Bool -> Nat) (cm : CompF Found.Pnp267.T (fun x => tr (m x))) (B : PE)
    (hm : forall w : List Bool, m (Found.Pnp261.fET w) <= pe B w.length) (hmx : forall x : List Bool, m x <= pe B x.length) :
    CompF Found.Pnp267.T (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz) d) m) /\
    forall x, (Exists fun s : List Bool => s.length = m x /\ pZ Tz mz (enc x s) = true /\
        gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz (enc x s) = true) ->
      (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz) d) m x).length = m x /\
      pZ Tz mz (enc x (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz) d) m x)) = true /\
      gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz
        (enc x (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz) d) m x)) = true := by
  have RT : forall z, (fun z => pow2 (mz z) = (Tz z).length) z -> Found.Pnp267.T z := fun _ _ => trivial
  have mo : forall (h : List Bool -> List Bool), CompF Found.Pnp267.T h -> CompF (fun z => pow2 (mz z) = (Tz z).length) h :=
    fun h c => Found.Owf219.cf_mono _ _ h c RT
  have cG : BF (fun z => pow2 (mz z) = (Tz z).length) (gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz) :=
    bf_goodSeeds hpN Pt Bh2 hB2 cPt hPt jf jl cj hjn PJ hJ (fun z => pow2 (mz z) = (Tz z).length) Af wf af sf Az wz az Kz
      (mo _ cA) (mo _ cw) (mo _ ca) (mo _ cK) (mo _ cs) (fun z _ => hA z) (fun z _ => hw z) (fun z _ => ha z)
      (fun z _ => bA z) (fun z _ => bw z) (fun z _ => ba z) (fun z _ => bK z) (fun z _ => bs z)
      Tz (mo _ cT) nz Lz lz hz (mo _ cn) (mo _ cL) (mo _ cl) (mo _ ch) rz (mo _ cr) mz (mo _ cmz) Bm hbm
      (fun z h => h) (fun z _ => hj0 _)
  have cb : BF Found.Pnp267.T (pZ Tz mz) :=
    Found.Pnp3289.bf_isPow Found.Pnp267.T (fun z => (Tz z).length) mz cTl cTl1 cmz P (fun z _ => hP z)
  exact Found.Pnp3305.find_guard hpN (fun z => pow2 (mz z) = (Tz z).length) (pZ Tz mz) (gZ jl Az wz az Kz sf Tz nz Lz lz hz rz mz) d
    cb cG (pZ_imp Tz mz) hd m cm B hm hmx

end Found.Pnp3309

#print axioms Found.Pnp3309.pZ_imp
#print axioms Found.Pnp3309.find_goodSeed
