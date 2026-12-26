/-
  T330 piece 3073. found/Pnp3073 -- H67 route (i), MagU piece MU3c-11: what a round outputs.
  Every element of mapC l is (cntL a, q) for some (a, q) in l (mapC_inv). So when the candidate list is not empty the
  round's output (Pnp3033 round_mem) is (cntL a, q) for a candidate (a, q) (round_cand), and any property that holds of
  (cntL a, q) for every candidate holds of the output (round_pres). This is the step that keeps the loop invariant of
  Pnp3071: the current point after a round is always the count and point of some candidate of that round.
    * mapC_inv, round_cand, round_pres.
  CIC dependence: none.
-/
import found.Pnp3033
namespace Found.Pnp3073
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL mapC)
open Found.Pnp3033 (roundT round_mem)

theorem mapC_inv {P : Type} (y : Nat × P) : forall l : List (List Bool × P),
    List.Mem y (mapC l) -> Exists (fun a => Exists (fun q => List.Mem (a, q) l /\ y = (cntL a, q)))
  | [], h => nomatch h
  | (a, q) :: l, h => by
    cases h with
    | head => exact Exists.intro a (Exists.intro q (And.intro (List.Mem.head _) rfl))
    | tail _ h' =>
      cases mapC_inv y l h' with
      | intro a' ha => cases ha with
        | intro q' hq => exact Exists.intro a' (Exists.intro q' (And.intro (List.Mem.tail _ hq.1) hq.2))

variable {G : List Ty} {T : Ty}

/-- **the round's output is the count and point of a candidate.** -/
theorem round_cand (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) (r : Env G)
    (h : den cands r ≠ []) :
    Exists (fun a => Exists (fun q => List.Mem (a, q) (den cands r) /\ den (roundT y0 cands) r = (cntL a, q))) :=
  mapC_inv _ _ (round_mem y0 cands r h)

/-- **a property of all candidates' (count, point) holds of the output.** -/
theorem round_pres (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) (r : Env G)
    (h : den cands r ≠ []) (Pp : Ty.D (CT T) -> Prop)
    (hP : forall a q, List.Mem (a, q) (den cands r) -> Pp (cntL a, q)) :
    Pp (den (roundT y0 cands) r) :=
  match round_cand y0 cands r h with
  | Exists.intro a (Exists.intro q hq) => by
    rw [hq.2]
    exact hP a q hq.1

end Found.Pnp3073

#print axioms Found.Pnp3073.mapC_inv
#print axioms Found.Pnp3073.round_cand
#print axioms Found.Pnp3073.round_pres
