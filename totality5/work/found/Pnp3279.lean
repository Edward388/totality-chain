/-
  T330 piece 3279. found/Pnp3279 -- H67 route (i), MagU piece MU3c-28b-6r16g-4c: the round loop from the original
  input. If the parts of the layout are computed on R (as in cf_zI, Pnp3277) and on R they meet the seed and point
  conditions (M <= |gs|, 0 < |gs|, every selected seed is a word-list code, every point y has 2^|y| = |T|), then the
  layout input lies in RZ (rz_of), and under NPinP the round loop of cf_loopZ (Pnp3271) applied to it is one program
  on R (cf_loopT).
    * rz_of, cf_loopT.
  CIC dependence: none.
-/
import found.Pnp3277
namespace Found.Pnp3279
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
open Found.Pnp3160 (selS)
open Found.Pnp3166 (QF)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)
open Found.Pnp3265 (zI x0Z)
open Found.Pnp3271 (RZ cf_loopZ)

theorem rz_of (M : Nat) (T : List Bool) (n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool) (pts : List (List Bool))
    (h1 : M <= gs.length) (h2 : 0 < gs.length)
    (h3 : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (h4 : forall y, List.Mem y pts -> pow2 y.length = T.length) : RZ (zI M T n L l hh gs rest pts) :=
  ⟨M, T, n, L, l, hh, gs, rest, pts, rfl, h1, h2, h3, h4⟩

/-- **the round loop from the original input.** -/
theorem cf_loopT (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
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
    (pz : List Bool -> List (List Bool)) (cp : CompF R (fun z => cList (fun x => x) (pz z)))
    (h1 : forall z, R z -> Mz z <= (gsz z).length) (h2 : forall z, R z -> 0 < (gsz z).length)
    (h3 : forall z, R z -> forall m, m < (gsz z).length ->
      Exists fun ws : List (List Bool) => selS (gsz z) m = cList (fun x => x) ws)
    (h4 : forall z, R z -> forall y, List.Mem y (pz z) -> pow2 y.length = (Tz z).length) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
      (jl (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (pz z)))
      (x0Z (zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (pz z)))) :=
  cf_comp R RZ (fun z => zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (pz z))
    (fun w => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl w) (x0Z w))
    (Found.Pnp3277.cf_zI R mf Mz cm hm hMz Tz cT nz Lz lz hz cn cL cl ch gsz cg rz cr pz cp)
    (cf_loopZ hpN Pt Bh2 hB2 cPt hPt jf jl cj hjn PJ hJ)
    (fun z hz => rz_of _ _ _ _ _ _ _ _ _ (h1 z hz) (h2 z hz) (h3 z hz) (h4 z hz))

end Found.Pnp3279

#print axioms Found.Pnp3279.rz_of
#print axioms Found.Pnp3279.cf_loopT
