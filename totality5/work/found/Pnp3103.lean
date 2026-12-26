/-
  T330 piece 3103. found/Pnp3103 -- H67 route (i), MagU piece MU3c-25c: one round with context-aware points.
  The candidate-list program with context-aware points (cf_cands2, cands2_val of Pnp3102) on inputs of the round
  shape gives the code of usOf2 (cf_usC2), and with the point program plugged in, one round of the decider over these
  candidates is one program (cf_roundC2, by cf_round2 of Pnp3063). These are cf_usC and cf_roundC of Pnp3065 with the
  point of a candidate allowed to depend on the round context.
    * cf_usC2, cf_roundC2.
  CIC dependence: none.
-/
import found.Pnp3102
import found.Pnp3065
namespace Found.Pnp3103
set_option autoImplicit false
open Found.Pnp4 (enc)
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
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner)
open Found.Pnp3063 (cf_round2)
open Found.Pnp3101 (candP2)
open Found.Pnp3102 (usOf2 cf_cands2 cands2_val)

variable {T : Ty}

theorem cf_usC2 (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall w, Pt w = cV (vc T (pt w))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (xs ys : List Bool -> List (List Bool))
    (hz : forall z, R z -> z = enc (enc (cList (fun x => x) (xs z)) (c0 z)) (enc (cList (fun x => x) (ys z)) []))
    (hR : forall z, R z -> RM (fun w => D (inner w)) Cc (candP2 qf Pt) Bh z) :
    CompF R (fun w => mapR (candP2 qf Pt) [] w ++ NIL) /\
    (forall z, R z -> mapR (candP2 qf Pt) [] z ++ NIL =
      cV (vc (.list (.prod (.list .bool) T)) (usOf2 qf pt (c0 z) (xs z) (ys z)))) :=
  And.intro (cf_mono _ R _ (cf_cands2 qf Pt D Cc Bh cA cPt hd0) hR)
    (fun z h => (congrArg (fun w => mapR (candP2 qf Pt) [] w ++ NIL) (hz z h)).trans
      (cands2_val qf Pt pt hPt (c0 z) (xs z) (ys z)))

/-- **one round of the decider with the candidate program plugged in.** -/
theorem cf_roundC2 (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall w, Pt w = cV (vc T (pt w))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (xs ys : List Bool -> List (List Bool))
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
  let h := cf_usC2 R qf Pt pt hPt D Cc Bh cA cPt hd0 c0 xs ys hz hR
  cf_round2 R Y (fun w => mapR (candP2 qf Pt) [] w ++ NIL) ya (fun z => usOf2 qf pt (c0 z) (xs z) (ys z))
    QW QM QE QK QP cY h.1 hY h.2 hK hp hW hy h8 hM hE

end Found.Pnp3103

#print axioms Found.Pnp3103.cf_usC2
#print axioms Found.Pnp3103.cf_roundC2
