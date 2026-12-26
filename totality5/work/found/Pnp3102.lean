/-
  T330 piece 3102. found/Pnp3102 -- H67 route (i), MagU piece MU3c-25b: the candidate list with context-aware points.
  On the round input, the context-aware candidate step candP2 of Pnp3101 gives the code of (answers of y, pt2 c0 y)
  (candP2_code), and mapped over the candidate strings followed by NIL it gives the VL code of the list usOf2 of
  pairs (answers, pt2 c0 y) (cands2_val, by listC_val of Pnp3058). The map program is one program (cf_cands2).
    * usOf2, candP2_code, cf_cands2, cands2_val.
  CIC dependence: none.
-/
import found.Pnp3101
namespace Found.Pnp3102
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Owf219 (CompF)
open Found.Pnp1001 (mapR RM)
open Found.Pnp614 (cList)
open Found.Pnp3037 (mapB)
open Found.Pnp3056 (ansC ansC_val)
open Found.Pnp3058 (cf_listC listC_val)
open Found.Pnp3060 (inner)
open Found.Pnp3061 (ansOf vc_mapPair)
open Found.Pnp3101 (candP2 candP2_val cf_candP2)

variable {T : Ty}

/-- the candidate list with context-aware points. -/
def usOf2 (qf : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (c0 : List Bool) (xs ys : List (List Bool)) :
    List (List Bool × Ty.D T) :=
  ys.map (fun y => (ansOf qf c0 xs y, pt2 (enc c0 y)))

theorem candP2_code (qf Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (hPt : forall w, Pt w = cV (vc T (pt2 w)))
    (c0 y : List Bool) (xs : List (List Bool)) :
    candP2 qf Pt (enc (enc (cList (fun x => x) xs) c0) (enc y [])) =
      enc (cV (.cons (vc (.list .bool) (ansOf qf c0 xs y)) (vc T (pt2 (enc c0 y))))) [] := by
  rw [candP2_val, ansC_val, hPt]
  rfl

theorem cf_cands2 (qf Pt : List Bool -> List Bool) (D Cc : List Bool -> Prop) (Bh : Found.Pnp3.PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] [])))) :
    CompF (RM (fun w => D (inner w)) Cc (candP2 qf Pt) Bh) (fun w => mapR (candP2 qf Pt) [] w ++ NIL) :=
  cf_listC _ Cc (candP2 qf Pt) Bh (cf_candP2 qf Pt D cA cPt) hd0

/-- **the value: the VL code of the candidate list with context-aware points.** -/
theorem cands2_val (qf Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T)
    (hPt : forall w, Pt w = cV (vc T (pt2 w))) (c0 : List Bool) (xs ys : List (List Bool)) :
    mapR (candP2 qf Pt) [] (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])) ++ NIL =
      cV (vc (.list (.prod (.list .bool) T)) (usOf2 qf pt2 c0 xs ys)) := by
  rw [listC_val (candP2 qf Pt) (enc (cList (fun x => x) xs) c0)
    (fun y => V.cons (vc (.list .bool) (ansOf qf c0 xs y)) (vc T (pt2 (enc c0 y))))
    (fun y => candP2_code qf Pt pt2 hPt c0 y xs) ys]
  exact congrArg cV (vc_mapPair (A := .list .bool) (fun y => ((ansOf qf c0 xs y : Ty.D (.list .bool)), pt2 (enc c0 y))) ys).symm

end Found.Pnp3102

#print axioms Found.Pnp3102.candP2_code
#print axioms Found.Pnp3102.cf_cands2
#print axioms Found.Pnp3102.cands2_val
