/-
  T330 piece 3219. found/Pnp3219 -- H67 route (i), MagU piece MU3c-28b-6r15b: the candidate pairs of a loop state. Each
  entry of the round's candidate list usOf2 pairs an answer list as long as the seed list with the point of some
  candidate (usOf2_mem). In a state with SShP the seed list has at most |s| entries (xs_shP, Pnp3217), so the answer part
  of each pair has length at most |s|, and the point part has code length at most P whenever every candidate's point
  does (hpb_shP). This is the hypothesis hpb of cf_loopG5 (Pnp3213) with QM := x, reduced to a bound on the points.
    * usOf2_mem, hpb_shP.
  CIC dependence: none.
-/
import found.Pnp3217
namespace Found.Pnp3219
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3061 (ansOf)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3082 (ansOf_len mem_map_inv)
open Found.Pnp3102 (usOf2)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)

theorem usOf2_mem {TT : Ty} (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D TT) (c0 : List Bool)
    (xs ys : List (List Bool)) (p : List Bool × Ty.D TT) (h : List.Mem p (usOf2 qf pt c0 xs ys)) :
    p.1.length = xs.length /\ Exists (fun y => List.Mem y ys /\ pt (enc c0 y) = p.2) :=
  Exists.elim (mem_map_inv (fun y => (ansOf qf c0 xs y, pt (enc c0 y))) p ys h) (fun y hy =>
    And.intro (by rw [← hy.2]; exact ansOf_len qf c0 xs y) (Exists.intro y (And.intro hy.1 (congrArg Prod.snd hy.2))))

/-- **the candidate pairs of a state with SShP: answers at most |s| long, points bounded by the point bound.** -/
theorem hpb_shP (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D TP) (s : List Bool) (h : SShP s) (P : Nat)
    (hP : forall y, List.Mem y (ysS s) -> (cV (vc TP (pt (enc (c0S s) y)))).length <= P) :
    forall p, List.Mem p (usOf2 qf pt (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= s.length /\ (cV (vc TP p.2)).length <= P := by
  intro p hp
  have hm := usOf2_mem qf pt (c0S s) (xsS s) (ysS s) p hp
  refine And.intro ?_ ?_
  · rw [hm.1]; exact Found.Pnp3217.xs_shP s h
  · match hm.2 with
    | Exists.intro y hy =>
      rw [← hy.2]
      exact hP y hy.1

end Found.Pnp3219

#print axioms Found.Pnp3219.usOf2_mem
#print axioms Found.Pnp3219.hpb_shP
