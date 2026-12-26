/-
  T330 piece 3061. found/Pnp3061 -- H67 route (i), MagU piece MU3c-5: the code of the whole candidate list by one
  program. The outer map program over the candidates y, with the candidate piece candP of Pnp3060, followed by NIL,
  is one program (cf_candsC, from cf_listC of Pnp3058); on the coded candidate list its output is the VL code of the
  list of pairs (answers of y, point of y) (candsC_val), using that the VL code of a mapped pair list is the list of
  pair codes (vc_mapPair).
    * vc_mapPair, ansOf, cf_candsC, candsC_val.
  CIC dependence: none.
-/
import found.Pnp3060
namespace Found.Pnp3061
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf219 (CompF)
open Found.Pnp1001 (mapR RM)
open Found.Pnp614 (cList)
open Found.Pnp3037 (mapB)
open Found.Pnp3056 (ansC)
open Found.Pnp3058 (cf_listC listC_val)
open Found.Pnp3060 (inner candP candP_val)

theorem vc_mapPair {X : Type} {A T : Ty} (g : X -> Ty.D A × Ty.D T) : forall ys : List X,
    vc (.list (.prod A T)) (ys.map g) = vcL (fun v => v) (ys.map (fun y => V.cons (vc A (g y).1) (vc T (g y).2)))
  | [] => rfl
  | y :: ys => congrArg (V.cons (V.cons (vc A (g y).1) (vc T (g y).2))) (vc_mapPair g ys)

/-- the answers of candidate y in context c0 over the seeds xs. -/
def ansOf (qf : List Bool -> List Bool) (c0 : List Bool) (xs : List (List Bool)) (y : List Bool) : List Bool :=
  mapB (fun x => Found.Pnp2676.HitL (qf (enc (enc c0 y) (enc x [])))) xs

theorem cf_candsC (qf Pt : List Bool -> List Bool) (D Cc : List Bool -> Prop) (Bh : Found.Pnp3.PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] [])))) :
    CompF (RM (fun w => D (inner w)) Cc (candP qf Pt) Bh) (fun w => mapR (candP qf Pt) [] w ++ NIL) :=
  cf_listC _ Cc (candP qf Pt) Bh (Found.Pnp3060.cf_candP qf Pt D cA cPt) hd0

/-- **the value: the VL code of the candidate list.** -/
theorem candsC_val {T : Ty} (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (c0 : List Bool) (xs ys : List (List Bool)) :
    mapR (candP qf Pt) [] (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])) ++ NIL =
      cV (vc (.list (.prod (.list .bool) T)) (ys.map (fun y => ((ansOf qf c0 xs y : Ty.D (.list .bool)), pt y)))) := by
  rw [listC_val (candP qf Pt) (enc (cList (fun x => x) xs) c0)
    (fun y => V.cons (vc (.list .bool) (ansOf qf c0 xs y)) (vc T (pt y)))
    (fun y => candP_val qf Pt (fun y => vc T (pt y)) hPt c0 y xs) ys]
  exact congrArg cV (vc_mapPair (A := .list .bool) (fun y => ((ansOf qf c0 xs y : Ty.D (.list .bool)), pt y)) ys).symm

end Found.Pnp3061

#print axioms Found.Pnp3061.vc_mapPair
#print axioms Found.Pnp3061.cf_candsC
#print axioms Found.Pnp3061.candsC_val
