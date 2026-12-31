/-
  T330 piece 3317. found/Pnp3317 -- H67 route (i), MagU piece U3c-6b-3: the goodness test with varying-width seeds.
  Pnp3303 ran the goodness test of the loop with the seed list seedsA of Pnp3285, whose words all have one length. Round
  m needs words of length m n + m (Pnp3314), so the test is restated with gs = seedsB A Ad w wd a (K + 1) s [] (Pnp3314),
  which is one program (Pnp3316.cf_seedsB), has K + 1 entries (len_seedsB) and only word-list codes (seedsB_cl); then
  bf_goodLoop (Pnp3301) gives, under NPinP, one Boolean program for the goodness test (bf_goodSeedsB).
    * bf_goodSeedsB.
  CIC dependence: none.
-/
import found.Pnp3301
import found.Pnp3287
import found.Pnp3316
namespace Found.Pnp3317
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
open Found.Pnp3314 (seedsB seedsB_cl len_seedsB)
open Found.Pnp3316 (cf_seedsB)
open Found.Pnp8 (allBits)

/-- **the goodness test with varying-width seeds cut from bits is one Boolean program under NPinP.** -/
theorem bf_goodSeedsB (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF RZ jf)
    (hjn : forall z, RZ z -> jf z = tr (jl z)) (PJ : PE) (hJ : forall z, RZ z -> jl z <= pe PJ z.length)
    (R : List Bool -> Prop) (Af Adf wf wdf af sf : List Bool -> List Bool) (Az Adz wz wdz az Kz : List Bool -> Nat)
    (cA : CompF R Af) (cAd : CompF R Adf) (cw : CompF R wf) (cwd : CompF R wdf) (ca : CompF R af) (cK : CompF R (fun z => tr (Kz z + 1))) (cs : CompF R sf)
    (hA : forall z, R z -> Af z = tr (Az z)) (hAd : forall z, R z -> Adf z = tr (Adz z)) (hw : forall z, R z -> wf z = tr (wz z))
    (hwd : forall z, R z -> wdf z = tr (wdz z)) (ha : forall z, R z -> af z = tr (az z))
    (bA : forall z, R z -> Az z <= z.length) (bAd : forall z, R z -> Adz z <= z.length) (bw : forall z, R z -> wz z <= z.length)
    (bwd : forall z, R z -> wdz z <= z.length) (ba : forall z, R z -> az z <= z.length)
    (bK : forall z, R z -> Kz z + 1 <= z.length) (bs : forall z, R z -> (sf z).length <= z.length)
    (Tz : List Bool -> List Bool) (cT : CompF R Tz)
    (nz Lz lz hz : List Bool -> Nat) (cn : CompF R (fun z => tr (nz z))) (cL : CompF R (fun z => tr (Lz z)))
    (cl : CompF R (fun z => tr (lz z))) (ch : CompF R (fun z => tr (hz z)))
    (rz : List Bool -> List Bool) (cr : CompF R rz)
    (mz : List Bool -> Nat) (cmz : CompF R (fun z => tr (mz z))) (Bm : PE)
    (hbm : forall z, R z -> pow2 (mz z) * (mz z + mz z + 2) <= pe Bm z.length)
    (hTm : forall z, R z -> pow2 (mz z) = (Tz z).length)
    (hj : forall z, R z -> 0 < jl (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z)
      (seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))) :
    Found.Pnp1010.BF R (fun z => Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ
      (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
        (jl (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))))
        (x0Z (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))))))) :=
  Found.Pnp3301.bf_goodLoop hpN Pt Bh2 hB2 cPt hPt jf jl cj hjn PJ hJ R (fun z => tr (Kz z + 1)) (fun z => Kz z + 1) cK
    (fun _ _ => rfl) bK Tz cT nz Lz lz hz cn cL cl ch
    (fun z => seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) [])
    (cf_seedsB R Af Adf wf wdf af (fun z => tr (Kz z + 1)) sf Az Adz wz wdz az (fun z => Kz z + 1) cA cAd cw cwd ca cK cs
      hA hAd hw hwd ha (fun _ _ => rfl) bA bAd bw bwd ba bK bs)
    rz cr mz cmz Bm hbm hTm
    (fun z _ => by rw [len_seedsB]; exact Nat.le_add_right _ _)
    (fun z _ => by rw [len_seedsB]; exact Nat.lt_of_lt_of_le (Nat.succ_pos (Kz z)) (Nat.le_add_right _ _))
    (fun z _ => seedsB_cl (Adz z) (wdz z) (az z) (Kz z + 1) (Az z) (wz z) (sf z) [] Found.Pnp3287.allCL_nil)
    hj

end Found.Pnp3317

#print axioms Found.Pnp3317.bf_goodSeedsB
