/-
  T330 piece 3265. found/Pnp3265 -- H67 route (i), MagU piece MU3c-28b-6r16g-1: the loop start from a fixed input
  layout. An input z = enc A (enc C P) carries the seed code A, the context C and the point code P. x0Z z builds the
  loop start st A C P Y0 by projections (cf_x0Z, x0Z_val), so the shape hypothesis hst of cf_loopG8 holds on the
  layout zI M T n L l hh gs rest pts (hst_zI), and with the decoders xsZ, cRZ, ysZ (unL on the parts, Pnp3078) the
  hypothesis hx0 holds on every input whose seed and point parts are list codes (hx0_of).
    * Y0, x0Z, cf_x0Z, x0Z_val, zI, hst_zI, xsZ, cRZ, ysZ, len_A, len_P, hx0_of.
  CIC dependence: none.
-/
import found.Pnp3238
import found.Pnp3078
namespace Found.Pnp3265
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3028 (CT)
open Found.Pnp3069 (st)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG)
open Found.Pnp3192 (TP)
open Found.Pnp3078 (unL unL_cList len_fst len_snd)

/-- the empty answer table code of the loop start. -/
def Y0 : List Bool := cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))

/-- the loop start built from the three parts of the input. -/
def x0Z (z : List Bool) : List Bool := st (fET z) (fET (sET z)) (sET (sET z)) Y0

theorem cf_x0Z (R : List Bool -> Prop) : CompF R x0Z := by
  have c1 : CompF R (fun z => fET (sET z)) :=
    cf_comp R (fun _ => True) sET fET (cf_mono _ R sET cf_sET (fun _ _ => True.intro)) cf_fET (fun _ _ => True.intro)
  have c2 : CompF R (fun z => sET (sET z)) :=
    cf_comp R (fun _ => True) sET sET (cf_mono _ R sET cf_sET (fun _ _ => True.intro)) cf_sET (fun _ _ => True.intro)
  have c0 : CompF R fET := cf_mono _ R fET cf_fET (fun _ _ => True.intro)
  exact cf_cons2 R _ _ (cf_cons2 R _ _ c0 (cf_cons2 R _ _ (cf_const R Y0) c1)) c2

theorem x0Z_val (A C P : List Bool) : x0Z (enc A (enc C P)) = st A C P Y0 := by
  show st (fET (enc A (enc C P))) (fET (sET (enc A (enc C P)))) (sET (sET (enc A (enc C P)))) Y0 = st A C P Y0
  rw [fET_enc, sET_enc, fET_enc, sET_enc]

/-- the input layout of the loop. -/
def zI (M : Nat) (T : List Bool) (n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool) (pts : List (List Bool)) :
    List Bool :=
  enc (cList (fun x => x) (seedL tr M)) (enc (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
    (enc (cList (fun x => x) pts) []))

/-- **the shape hypothesis hst holds on the layout.** -/
theorem hst_zI (M : Nat) (T : List Bool) (n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool)
    (pts : List (List Bool)) :
    x0Z (zI M T n L l hh gs rest pts) = st (cList (fun x => x) (seedL tr M))
      (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) pts) [])
      (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))) :=
  x0Z_val _ _ _

/-- decoders of the seed list, the context and the point list. -/
def xsZ (z : List Bool) : List (List Bool) := unL z.length (fET z)
def cRZ (z : List Bool) : List Bool := fET (sET z)
def ysZ (z : List Bool) : List (List Bool) := unL z.length (fET (sET (sET z)))

theorem len_A (A C P : List Bool) : A.length <= (enc A (enc C P)).length := len_fst A (enc C P)

theorem len_P (A C Q W : List Bool) : Q.length <= (enc A (enc C (enc Q W))).length :=
  Nat.le_trans (len_fst Q W) (Nat.le_trans (len_snd C (enc Q W)) (len_snd A (enc C (enc Q W))))

/-- **the hypothesis hx0 holds on every layout input whose parts are list codes.** -/
theorem hx0_of (xs ys : List (List Bool)) (C : List Bool) :
    x0Z (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) =
      st (cList (fun x => x) (xsZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))))
        (cRZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))))
        (enc (cList (fun x => x) (ysZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))))) [])
        (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))) := by
  have hxs : xsZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = xs := by
    show unL _ (fET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))) = xs
    rw [fET_enc]
    exact unL_cList xs _ (len_A _ _ _)
  have hys : ysZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = ys := by
    show unL _ (fET (sET (sET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))))) = ys
    rw [sET_enc, sET_enc, fET_enc]
    exact unL_cList ys _ (len_P _ _ _ _)
  have hc : cRZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = C := by
    show fET (sET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))) = C
    rw [sET_enc, fET_enc]
  rw [hxs, hys, hc]
  exact x0Z_val _ _ _

end Found.Pnp3265

#print axioms Found.Pnp3265.cf_x0Z
#print axioms Found.Pnp3265.x0Z_val
#print axioms Found.Pnp3265.hst_zI
#print axioms Found.Pnp3265.len_A
#print axioms Found.Pnp3265.len_P
#print axioms Found.Pnp3265.hx0_of
