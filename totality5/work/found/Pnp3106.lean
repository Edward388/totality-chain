/-
  T330 piece 3106. found/Pnp3106 -- H67 route (i), MagU piece MU3c-25f: context-aware rounds with a local point law.
  Pnp3102 and Pnp3103 ask that the point program Pt code the point function pt on every input. A point that reads
  the point list of the current value out of the context is only right where the context is a real value code. Here
  the candidate list (cands2_valL) and one round (cf_usC2L, cf_roundC2L) ask Pt w = code of pt w only for
  w = enc (c0 z) y with z an input of the round, which is all their proofs use.
    * candP2_codeL, cands2_valL, cf_usC2L, cf_roundC2L.
  CIC dependence: none.
-/
import found.Pnp3103
namespace Found.Pnp3106
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_mono)
open Found.Pnp1001 (mapR RM)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3051 (candW)
open Found.Pnp3052 (GR)
open Found.Pnp3056 (ansC ansC_val)
open Found.Pnp3058 (listC_val)
open Found.Pnp3060 (inner)
open Found.Pnp3061 (ansOf vc_mapPair)
open Found.Pnp3063 (cf_round2)
open Found.Pnp3101 (candP2 candP2_val)
open Found.Pnp3102 (usOf2 cf_cands2)

variable {T : Ty}

theorem candP2_codeL (qf Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (c0 y : List Bool)
    (hPt : Pt (enc c0 y) = cV (vc T (pt2 (enc c0 y)))) (xs : List (List Bool)) :
    candP2 qf Pt (enc (enc (cList (fun x => x) xs) c0) (enc y [])) =
      enc (cV (.cons (vc (.list .bool) (ansOf qf c0 xs y)) (vc T (pt2 (enc c0 y))))) [] := by
  rw [candP2_val, ansC_val, hPt]
  rfl

theorem cands2_valL (qf Pt : List Bool -> List Bool) (pt2 : List Bool -> Ty.D T) (c0 : List Bool)
    (hPt : forall y, Pt (enc c0 y) = cV (vc T (pt2 (enc c0 y)))) (xs ys : List (List Bool)) :
    mapR (candP2 qf Pt) [] (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])) ++ NIL =
      cV (vc (.list (.prod (.list .bool) T)) (usOf2 qf pt2 c0 xs ys)) := by
  rw [listC_val (candP2 qf Pt) (enc (cList (fun x => x) xs) c0)
    (fun y => V.cons (vc (.list .bool) (ansOf qf c0 xs y)) (vc T (pt2 (enc c0 y))))
    (fun y => candP2_codeL qf Pt pt2 c0 y (hPt y) xs) ys]
  exact congrArg cV (vc_mapPair (A := .list .bool) (fun y => ((ansOf qf c0 xs y : Ty.D (.list .bool)), pt2 (enc c0 y))) ys).symm

theorem cf_usC2L (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (c0 : List Bool -> List Bool) (hPt : forall z, R z -> forall y, Pt (enc (c0 z) y) = cV (vc T (pt (enc (c0 z) y)))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (xs ys : List Bool -> List (List Bool))
    (hz : forall z, R z -> z = enc (enc (cList (fun x => x) (xs z)) (c0 z)) (enc (cList (fun x => x) (ys z)) []))
    (hR : forall z, R z -> RM (fun w => D (inner w)) Cc (candP2 qf Pt) Bh z) :
    CompF R (fun w => mapR (candP2 qf Pt) [] w ++ NIL) /\
    (forall z, R z -> mapR (candP2 qf Pt) [] z ++ NIL =
      cV (vc (.list (.prod (.list .bool) T)) (usOf2 qf pt (c0 z) (xs z) (ys z)))) :=
  And.intro (cf_mono _ R _ (cf_cands2 qf Pt D Cc Bh cA cPt hd0) hR)
    (fun z h => (congrArg (fun w => mapR (candP2 qf Pt) [] w ++ NIL) (hz z h)).trans
      (cands2_valL qf Pt pt (c0 z) (hPt z h) (xs z) (ys z)))

/-- **one round of the decider with the candidate program plugged in.** -/
theorem cf_roundC2L (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (c0 : List Bool -> List Bool) (hPt : forall z, R z -> forall y, Pt (enc (c0 z) y) = cV (vc T (pt (enc (c0 z) y)))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (xs ys : List Bool -> List (List Bool))
    (hz : forall z, R z -> z = enc (enc (cList (fun x => x) (xs z)) (c0 z)) (enc (cList (fun x => x) (ys z)) []))
    (hR : forall z, R z -> RM (fun w => D (inner w)) Cc (candP2 qf Pt) Bh z)
    (Y : List Bool -> List Bool) (ya : List Bool -> Ty.D (CT T)) (cY : CompF R Y)
    (hY : forall z, R z -> Y z = cV (vc (CT T) (ya z)))
    (QW QM QE QK QP : PE)
    (hK : forall z, R z -> (usOf2 qf pt (c0 z) (xs z) (ys z)).length <= pe QK z.length)
    (hp : forall z, R z -> forall p, List.Mem p (usOf2 qf pt (c0 z) (xs z) (ys z)) ->
      p.1.length <= pe QM z.length /\ (cV (vc T p.2)).length <= pe QP z.length)
    (hW : forall z, R z -> candW (pe QK z.length) (pe QM z.length) (pe QP z.length) <= pe QW z.length)
    (hy : forall z, R z -> (cV (vc (CT T) (ya z))).length <= pe QW z.length /\ Nat.le (ya z).1 (pe QM z.length))
    (h8 : forall z, R z -> 8 <= pe QW z.length) (hM : forall z, R z -> 6 * pe QM z.length + 2 <= pe QW z.length)
    (hE : forall z, R z -> (cV (envCode (Env.cons (t := CT T) (ya z)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (c0 z) (xs z) (ys z)) Env.nil)))).length <= pe QE z.length) :
    CompF R (fun z => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (c0 z) (xs z) (ys z)) Env.nil))))) :=
  let h := cf_usC2L R qf Pt pt c0 hPt D Cc Bh cA cPt hd0 xs ys hz hR
  cf_round2 R Y (fun w => mapR (candP2 qf Pt) [] w ++ NIL) ya (fun z => usOf2 qf pt (c0 z) (xs z) (ys z))
    QW QM QE QK QP cY h.1 hY h.2 hK hp hW hy h8 hM hE

end Found.Pnp3106

#print axioms Found.Pnp3106.candP2_codeL
#print axioms Found.Pnp3106.cands2_valL
#print axioms Found.Pnp3106.cf_usC2L
#print axioms Found.Pnp3106.cf_roundC2L
