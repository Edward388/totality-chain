/-
  T330 piece 3318. found/Pnp3318 -- H67 route (i), MagU piece U3c-6b-4: the guarded seed search with varying-width
  seeds. Pnp3309 searched seeds for the goodness test of Pnp3303, whose seed words all have one length; with the seed
  list seedsB of Pnp3314 (round m words of length m n + m) the goodness test is gZB (the function of Pnp3317), and under
  NPinP the search findS over the guard pZ (Pnp3309) and gZB is one program that returns a seed passing both whenever
  one exists (find_goodSeedB).
    * gZB, find_goodSeedB.
  CIC dependence: none.
-/
import found.Pnp3317
import found.Pnp3309
namespace Found.Pnp3318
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
open Found.Pnp3314 (seedsB)
open Found.Pnp8 (allBits)
open Found.Pnp3317 (bf_goodSeedsB)
open Found.Pnp3309 (pZ pZ_imp)
open Found.Pnp1010 (BF)
open Found.Pnp2194 (pwC)
open Found.Pnp3305 (Gd)

/-- the goodness test of the loop with varying-width seeds (the function of bf_goodSeedsB). -/
def gZB (jl : List Bool -> Nat) (Az Adz wz wdz az Kz : List Bool -> Nat) (sf Tz : List Bool -> List Bool)
    (nz Lz lz hz : List Bool -> Nat) (rz : List Bool -> List Bool) (mz : List Bool -> Nat) (z : List Bool) : Bool :=
  Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ
    (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
      (jl (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))))
      (x0Z (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))))))

/-- **the guarded seed search over the goodness test is one program under NPinP and finds a good seed when one
exists.** -/
theorem find_goodSeedB (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF RZ jf)
    (hjn : forall z, RZ z -> jf z = tr (jl z)) (PJ : PE) (hJ : forall z, RZ z -> jl z <= pe PJ z.length)
    (hj0 : forall y, 0 < jl y)
    (Af Adf wf wdf af sf : List Bool -> List Bool) (Az Adz wz wdz az Kz : List Bool -> Nat)
    (cA : CompF Found.Pnp267.T Af) (cAd : CompF Found.Pnp267.T Adf) (cw : CompF Found.Pnp267.T wf)
    (cwd : CompF Found.Pnp267.T wdf) (ca : CompF Found.Pnp267.T af)
    (cK : CompF Found.Pnp267.T (fun z => tr (Kz z + 1))) (cs : CompF Found.Pnp267.T sf)
    (hA : forall z, Af z = tr (Az z)) (hAd : forall z, Adf z = tr (Adz z)) (hw : forall z, wf z = tr (wz z))
    (hwd : forall z, wdf z = tr (wdz z)) (ha : forall z, af z = tr (az z))
    (bA : forall z, Az z <= z.length) (bAd : forall z, Adz z <= z.length) (bw : forall z, wz z <= z.length)
    (bwd : forall z, wdz z <= z.length) (ba : forall z, az z <= z.length)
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
    CompF Found.Pnp267.T (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz) d) m) /\
    forall x, (Exists fun s : List Bool => s.length = m x /\ pZ Tz mz (enc x s) = true /\
        gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz (enc x s) = true) ->
      (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz) d) m x).length = m x /\
      pZ Tz mz (enc x (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz) d) m x)) = true /\
      gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz
        (enc x (Found.Pnp3254.findS (Gd (pZ Tz mz) (gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz) d) m x)) = true := by
  have RT : forall z, (fun z => pow2 (mz z) = (Tz z).length) z -> Found.Pnp267.T z := fun _ _ => trivial
  have mo : forall (h : List Bool -> List Bool), CompF Found.Pnp267.T h -> CompF (fun z => pow2 (mz z) = (Tz z).length) h :=
    fun h c => Found.Owf219.cf_mono _ _ h c RT
  have cG : BF (fun z => pow2 (mz z) = (Tz z).length) (gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz) :=
    bf_goodSeedsB hpN Pt Bh2 hB2 cPt hPt jf jl cj hjn PJ hJ (fun z => pow2 (mz z) = (Tz z).length) Af Adf wf wdf af sf
      Az Adz wz wdz az Kz (mo _ cA) (mo _ cAd) (mo _ cw) (mo _ cwd) (mo _ ca) (mo _ cK) (mo _ cs) (fun z _ => hA z)
      (fun z _ => hAd z) (fun z _ => hw z) (fun z _ => hwd z) (fun z _ => ha z)
      (fun z _ => bA z) (fun z _ => bAd z) (fun z _ => bw z) (fun z _ => bwd z) (fun z _ => ba z) (fun z _ => bK z) (fun z _ => bs z)
      Tz (mo _ cT) nz Lz lz hz (mo _ cn) (mo _ cL) (mo _ cl) (mo _ ch) rz (mo _ cr) mz (mo _ cmz) Bm hbm
      (fun z h => h) (fun z _ => hj0 _)
  have cb : BF Found.Pnp267.T (pZ Tz mz) :=
    Found.Pnp3289.bf_isPow Found.Pnp267.T (fun z => (Tz z).length) mz cTl cTl1 cmz P (fun z _ => hP z)
  exact Found.Pnp3305.find_guard hpN (fun z => pow2 (mz z) = (Tz z).length) (pZ Tz mz) (gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz) d
    cb cG (pZ_imp Tz mz) hd m cm B hm hmx

end Found.Pnp3318

#print axioms Found.Pnp3318.find_goodSeedB
