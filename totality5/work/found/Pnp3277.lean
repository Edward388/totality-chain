/-
  T330 piece 3277. found/Pnp3277 -- H67 route (i), MagU piece MU3c-28b-6r16g-4b: the layout input as a program. If the
  table T, the numbers n, L, l, hh (in unary), the seed words gs, the rest of the context and the starting points pts
  are computed on R, and the seed count M is given in unary with M <= |z|, then the layout input
  zI M T n L l hh gs rest pts of the loop (Pnp3265) is computed on R (cf_zI, from cf_seedL of Pnp3275).
    * cf_zI.
  CIC dependence: none.
-/
import found.Pnp3275
namespace Found.Pnp3277
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp614 (cList)
open Found.Pnp3112 (seedL)
open Found.Pnp3265 (zI)

/-- **the layout input from programs for its parts.** -/
theorem cf_zI (R : List Bool -> Prop) (mf : List Bool -> List Bool) (Mz : List Bool -> Nat) (cm : CompF R mf)
    (hm : forall z, R z -> mf z = tr (Mz z)) (hMz : forall z, R z -> Mz z <= z.length)
    (Tz : List Bool -> List Bool) (cT : CompF R Tz)
    (nz Lz lz hz : List Bool -> Nat) (cn : CompF R (fun z => tr (nz z))) (cL : CompF R (fun z => tr (Lz z)))
    (cl : CompF R (fun z => tr (lz z))) (ch : CompF R (fun z => tr (hz z)))
    (gsz : List Bool -> List (List Bool)) (cg : CompF R (fun z => cList (fun x => x) (gsz z)))
    (rz : List Bool -> List Bool) (cr : CompF R rz)
    (pz : List Bool -> List (List Bool)) (cp : CompF R (fun z => cList (fun x => x) (pz z))) :
    CompF R (fun z => zI (Mz z) (Tz z) (nz z) (Lz z) (lz z) (hz z) (gsz z) (rz z) (pz z)) := by
  have cS := Found.Pnp3275.cf_seedL R mf Mz cm hm hMz
  have cctx : CompF R (fun z => enc (tr (hz z)) (enc (cList (fun x => x) (gsz z)) (rz z))) :=
    cf_cons2 R _ _ ch (cf_cons2 R _ _ cg cr)
  have cC : CompF R (fun z => enc (Tz z) (enc (tr (nz z)) (enc (tr (Lz z)) (enc (tr (lz z))
      (enc (tr (hz z)) (enc (cList (fun x => x) (gsz z)) (rz z))))))) :=
    cf_cons2 R _ _ cT (cf_cons2 R _ _ cn (cf_cons2 R _ _ cL (cf_cons2 R _ _ cl cctx)))
  have cP : CompF R (fun z => enc (cList (fun x => x) (pz z)) []) := cf_cons2 R _ _ cp (cf_const R [])
  exact cf_cons2 R _ _ cS (cf_cons2 R _ _ cC cP)

end Found.Pnp3277

#print axioms Found.Pnp3277.cf_zI
