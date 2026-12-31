/-
  T330 piece 3287. found/Pnp3287 -- H67 route (i), MagU piece U3c-4: the round loop on seeds cut from bits needs no
  guard. Take the seed list gs = seedsA A w a (K + 1) s [] (Pnp3285), the seed count M = K + 1 and no starting points.
  Then every layout condition of the loop holds by construction: M <= |gs| and 0 < |gs| (len_seedsA), every selected
  seed is a word-list code (seedsA_cl), and the point condition is empty. So under NPinP the round loop on
  zI (K + 1) T n L l hh gs rest [] is one program on any domain on which the parts are computed (cf_loopS), in
  particular on every input.
    * allCL_nil, cf_loopS.
  CIC dependence: none.
-/
import found.Pnp3285
import found.Pnp3279
namespace Found.Pnp3287
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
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
open Found.Pnp3285 (AllCL seedsA seedsA_cl len_seedsA cf_seeds)

theorem allCL_nil : AllCL [] := fun _ hm => absurd hm (Nat.not_lt_zero _)

/-- **the round loop on seeds cut from bits is one program.** -/
theorem cf_loopS (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF RZ jf)
    (hjn : forall z, RZ z -> jf z = tr (jl z)) (PJ : PE) (hJ : forall z, RZ z -> jl z <= pe PJ z.length)
    (R : List Bool -> Prop) (Af wf af sf : List Bool -> List Bool) (Az wz az Kz : List Bool -> Nat)
    (cA : CompF R Af) (cw : CompF R wf) (ca : CompF R af) (cK : CompF R (fun z => tr (Kz z + 1))) (cs : CompF R sf)
    (hA : forall z, R z -> Af z = tr (Az z)) (hw : forall z, R z -> wf z = tr (wz z)) (ha : forall z, R z -> af z = tr (az z))
    (bA : forall z, R z -> Az z <= z.length) (bw : forall z, R z -> wz z <= z.length) (ba : forall z, R z -> az z <= z.length)
    (bK : forall z, R z -> Kz z + 1 <= z.length) (bs : forall z, R z -> (sf z).length <= z.length)
    (Tz : List Bool -> List Bool) (cT : CompF R Tz)
    (nz Lz lz hz : List Bool -> Nat) (cn : CompF R (fun z => tr (nz z))) (cL : CompF R (fun z => tr (Lz z)))
    (cl : CompF R (fun z => tr (lz z))) (ch : CompF R (fun z => tr (hz z)))
    (rz : List Bool -> List Bool) (cr : CompF R rz) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))))
      (jl (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsA (Az z) (wz z) (az z) (Kz z + 1) (sf z) []) (rz z) []))
      (x0Z (zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (seedsA (Az z) (wz z) (az z) (Kz z + 1) (sf z) []) (rz z) []))) :=
  Found.Pnp3279.cf_loopT hpN Pt Bh2 hB2 cPt hPt jf jl cj hjn PJ hJ R (fun z => tr (Kz z + 1)) (fun z => Kz z + 1) cK
    (fun _ _ => rfl) bK Tz cT nz Lz lz hz cn cL cl ch
    (fun z => seedsA (Az z) (wz z) (az z) (Kz z + 1) (sf z) [])
    (cf_seeds R Af wf af (fun z => tr (Kz z + 1)) sf Az wz az (fun z => Kz z + 1) cA cw ca cK cs hA hw ha (fun _ _ => rfl)
      bA bw ba bK bs)
    rz cr (fun _ => []) (Found.Pnp271.cf_const R [])
    (fun z _ => by rw [len_seedsA]; exact Nat.le_add_right _ _)
    (fun z _ => by rw [len_seedsA]; exact Nat.lt_of_lt_of_le (Nat.succ_pos (Kz z)) (Nat.le_add_right _ _))
    (fun z _ => seedsA_cl (Az z) (wz z) (az z) (Kz z + 1) (sf z) [] allCL_nil)
    (fun _ _ y hy => nomatch hy)

end Found.Pnp3287

#print axioms Found.Pnp3287.allCL_nil
#print axioms Found.Pnp3287.cf_loopS
