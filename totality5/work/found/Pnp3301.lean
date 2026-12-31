/-
  T330 piece 3301. found/Pnp3301 -- H67 route (i), MagU piece U3c-5e-3: the goodness test of the loop over the
  candidates allBits m is one Boolean program. Put pz = allBits (mz z) into the loop of cf_loopT (Pnp3279), the list
  code computed by cf_allC (Pnp998); on R the table has length pow2 (mz z), so every candidate meets the point
  condition (cand_ok). If the round count jl is positive on the layout, the final state is in LS and its lastQ is in
  QIn (qin_loop, Pnp3300, with x0Z_val), so composing with cf_lastQ and bf_goodR gives, under NPinP, one program
  for z |-> goodT (gInF (lastQ (loop z))) on R (bf_goodLoop).
    * bf_goodLoop.
  CIC dependence: none.
-/
import found.Pnp3300
import found.Pnp3279
import found.Pnp998
import found.Pnp3291
namespace Found.Pnp3301
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF cf_comp)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3067 (stepR)
open Found.Pnp3078 (c0S)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3160 (selS ctxG)
open Found.Pnp3166 (QF)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)
open Found.Pnp3265 (zI x0Z)
open Found.Pnp3271 (RZ)
open Found.Pnp8 (allBits)

/-- **the goodness test of the loop over allBits m is one Boolean program under NPinP.** -/
theorem bf_goodLoop (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF RZ jf)
    (hjn : forall z, RZ z -> jf z = tr (jl z)) (PJ : PE) (hJ : forall z, RZ z -> jl z <= pe PJ z.length)
    (R : List Bool -> Prop) (mf : List Bool -> List Bool) (Mz : List Bool -> Nat) (cm : CompF R mf)
    (hm : forall z, R z -> mf z = tr (Mz z)) (hMz : forall z, R z -> Mz z <= z.length)
    (Tz : List Bool -> List Bool) (cT : CompF R Tz)
    (nz Lz lz hz : List Bool -> Nat) (cn : CompF R (fun z => tr (nz z))) (cL : CompF R (fun z => tr (Lz z)))
    (cl : CompF R (fun z => tr (lz z))) (ch : CompF R (fun z => tr (hz z)))
    (gsz : List Bool -> List (List Bool)) (cg : CompF R (fun z => cList (fun x => x) (gsz z)))
    (rz : List Bool -> List Bool) (cr : CompF R rz)
    (mz : List Bool -> Nat) (cmz : CompF R (fun z => tr (mz z))) (Bm : PE)
    (hbm : forall z, R z -> pow2 (mz z) * (mz z + mz z + 2) <= pe Bm z.length)
    (hTm : forall z, R z -> pow2 (mz z) = (Tz z).length)
    (h1 : forall z, R z -> Mz z <= (gsz z).length) (h2 : forall z, R z -> 0 < (gsz z).length)
    (h3 : forall z, R z -> forall m, m < (gsz z).length ->
      Exists fun ws : List (List Bool) => selS (gsz z) m = cList (fun x => x) ws)
    (hj : forall z, R z -> 0 < jl (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z)))) :
    Found.Pnp1010.BF R (fun z => Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ
      (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
        (jl (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z))))
        (x0Z (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z)))))))) := by
  have cLoop := Found.Pnp3279.cf_loopT hpN Pt Bh2 hB2 cPt hPt jf jl cj hjn PJ hJ R mf Mz cm hm hMz Tz cT nz Lz lz hz
    cn cL cl ch gsz cg rz cr (fun z => allBits (mz z)) (Found.Pnp998.cf_allC R mz cmz Bm hbm) h1 h2 h3
    (fun z hR y hy => (Found.Pnp3299.cand_ok (mz z) (Tz z) (hTm z hR) y hy).1)
  have hq : forall z, R z ->
      Found.Pnp3294.LS (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
        (jl (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z))))
        (x0Z (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z))))) /\
      Found.Pnp3147.QIn (Found.Pnp3294.lastQ (iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
        (jl (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z))))
        (x0Z (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (allBits (mz z)))))) := fun z hR => by
    unfold zI
    rw [Found.Pnp3265.x0Z_val]
    exact Found.Pnp3300.qin_loop _ _ (mz z) (Tz z) (hTm z hR) (nz z) (Lz z) (lz z) (ctxG (hz z) (gsz z) (rz z)) _ (hj z hR)
  have cQ := cf_comp R Found.Pnp3294.LS _ Found.Pnp3294.lastQ cLoop Found.Pnp3294.cf_lastQ (fun z hR => (hq z hR).1)
  exact cf_comp R Found.Pnp3147.QIn _ (fun w => [Found.Pnp3263.goodT (Found.Pnp3291.gInF w)]) cQ
    (Found.Pnp3291.bf_goodR hpN) (fun z hR => (hq z hR).2)

end Found.Pnp3301

#print axioms Found.Pnp3301.bf_goodLoop
