/-
  T330 piece 1012. found/Pnp1012 -- a record loop as a bounded checking stage (route (a)-2, route
  R1, the time count (viii): every loop of the universal check is a record loop (Pnp904) over T
  records; with a body that succeeds or fails within cb steps and a decided good-step condition,
  the loop is a StageSpecB (Pnp1011) with bound T (cb + 2) + 1, by the loop costs of Pnp912 and
  Pnp915).

  recloop_specB: from Inv 0 with T ones in the counter, the loop reaches Done with Inv T when every
  record is good, and Bad otherwise, within T (cb + 2) + 1 steps.
    * recloop_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1011
import found.Pnp915

namespace Found.Pnp1012

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop)
open Found.Pnp1011 (StageSpecB)

theorem recloop_specB (xs : List (List Bool)) (q : List IIns) (o K Done E Bad T cb : Nat)
    (Inv : Nat -> (Nat -> List Bool) -> Prop) (G : Nat -> Prop)
    (hK : forall t x x', Inv t x -> (forall i, Nat.beq i K = false -> x' i = x i) -> Inv t x')
    (hg : forall t x, t < T -> Inv t x -> G t ->
      Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x E y /\ Inv (t + 1) y /\ y K = x K)
    (hb : forall t x, t < T -> Inv t x -> (G t -> False) ->
      Exists fun N => Exists fun y => N <= cb /\ IRuns xs q N (o + 1) x Bad y)
    (dG : forall t, G t \/ (G t -> False)) (h : RecLoop q o K Done E) :
    StageSpecB xs q o Done Bad (fun x => Inv 0 x /\ x K = trs T) (Inv T) (forall t, t < T -> G t)
      (T * (cb + 2) + 1) := by
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N, y, b, R, i⟩ := Found.Pnp912.recloop_cost xs q o K Done E T cb Inv G hK hg h T 0 x
      (Nat.zero_add T) hx.1 hx.2 (fun t _ ht => hc t ht)
    exact ⟨N, y, b, R, i⟩
  · cases Found.Pnp967.all_or_first G dG T with
    | inl ha => exact absurd ha hn
    | inr hf =>
      obtain ⟨t0, ht0, hn0, hbef⟩ := hf
      exact Found.Pnp915.recloop_rej_cost xs q o K Done E Bad T cb Inv G hK hg hb h t0 ht0 hn0 T 0 x
        (Nat.zero_add T) (Nat.zero_le t0) hx.1 hx.2 (fun t _ ht => hbef t ht)

end Found.Pnp1012

#print axioms Found.Pnp1012.recloop_specB
