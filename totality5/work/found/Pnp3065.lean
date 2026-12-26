/-
  T330 piece 3065. found/Pnp3065 -- H67 route (i), MagU piece MU3c-7: one round with the candidate program plugged in.
  If on R the input has the shape enc (enc (code of the seeds xs) c0) (enc (code of the candidates ys) []) and lies in
  the domain of the candidate-list program (Pnp3061), then the candidate list of the round is
  ys.map (answers of y, point of y) and, with a program Y for the current point, one round of the decider is a program
  (cf_roundC; cf_round2 of Pnp3063 with U = the candidate-list program).
    * usOf, cf_usC, cf_roundC.
  CIC dependence: none.
-/
import found.Pnp3063
namespace Found.Pnp3065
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
open Found.Pnp3060 (inner candP)
open Found.Pnp3061 (ansOf cf_candsC candsC_val)
open Found.Pnp3063 (cf_round2)

variable {T : Ty}

/-- the candidate list of the round on input z. -/
def usOf (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (c0 : List Bool) (xs ys : List (List Bool)) :
    List (List Bool × Ty.D T) :=
  ys.map (fun y => (ansOf qf c0 xs y, pt y))

/-- the candidate-list program on the inputs of the right shape. -/
theorem cf_usC (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (xs ys : List Bool -> List (List Bool))
    (hz : forall z, R z -> z = enc (enc (cList (fun x => x) (xs z)) (c0 z)) (enc (cList (fun x => x) (ys z)) []))
    (hR : forall z, R z -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh z) :
    CompF R (fun w => mapR (candP qf Pt) [] w ++ NIL) /\
    (forall z, R z -> mapR (candP qf Pt) [] z ++ NIL =
      cV (vc (.list (.prod (.list .bool) T)) (usOf qf pt (c0 z) (xs z) (ys z)))) :=
  And.intro (cf_mono _ R _ (cf_candsC qf Pt D Cc Bh cA cPt hd0) hR)
    (fun z h => (congrArg (fun w => mapR (candP qf Pt) [] w ++ NIL) (hz z h)).trans
      (candsC_val qf Pt pt hPt (c0 z) (xs z) (ys z)))

/-- **one round of the decider with the candidate program plugged in.** -/
theorem cf_roundC (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (xs ys : List Bool -> List (List Bool))
    (hz : forall z, R z -> z = enc (enc (cList (fun x => x) (xs z)) (c0 z)) (enc (cList (fun x => x) (ys z)) []))
    (hR : forall z, R z -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh z)
    (Y : List Bool -> List Bool) (ya : List Bool -> Ty.D (CT T)) (cY : CompF R Y)
    (hY : forall z, R z -> Y z = cV (vc (CT T) (ya z)))
    (QW QM QE QK QP : PE)
    (hK : forall z, R z -> (usOf qf pt (c0 z) (xs z) (ys z)).length <= pe QK z.length)
    (hp : forall z, R z -> forall p, List.Mem p (usOf qf pt (c0 z) (xs z) (ys z)) ->
      p.1.length <= pe QM z.length /\ (cV (vc T p.2)).length <= pe QP z.length)
    (hW : forall z, R z -> candW (pe QK z.length) (pe QM z.length) (pe QP z.length) <= pe QW z.length)
    (hy : forall z, R z -> (cV (vc (CT T) (ya z))).length <= pe QW z.length /\ Nat.le (ya z).1 (pe QM z.length))
    (h8 : forall z, R z -> 8 <= pe QW z.length) (hM : forall z, R z -> 6 * pe QM z.length + 2 <= pe QW z.length)
    (hE : forall z, R z -> (cV (envCode (Env.cons (t := CT T) (ya z)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0 z) (xs z) (ys z)) Env.nil)))).length <= pe QE z.length) :
    CompF R (fun z => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0 z) (xs z) (ys z)) Env.nil))))) :=
  let h := cf_usC R qf Pt pt hPt D Cc Bh cA cPt hd0 c0 xs ys hz hR
  cf_round2 R Y (fun w => mapR (candP qf Pt) [] w ++ NIL) ya (fun z => usOf qf pt (c0 z) (xs z) (ys z))
    QW QM QE QK QP cY h.1 hY h.2 hK hp hW hy h8 hM hE

end Found.Pnp3065

#print axioms Found.Pnp3065.cf_usC
#print axioms Found.Pnp3065.cf_roundC
