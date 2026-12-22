/-
  T330 piece 2357. found/Pnp2357 -- the register check with its end state (cell 3, step (S0')).

  stkO p r pc s t runs the check stk of Pnp2300 for register r along the record t and returns the end counter and
  stack, or none when a pop of r does not see the recorded outcome. stkO_some: a result some (pf, sf) means
  stk p r pc s t = true, pf = replay p pc t and sf = fin p r pc s t (Pnp2302). stkO_none: none means
  stk p r pc s t = false. stkO_le: with WF p (Pnp2352) and pc <= |p| the end counter is at most |p|.
    * stkO, stkO_cons, stkO_some, stkO_none, stkO_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2356
import found.Pnp2302

namespace Found.Pnp2357

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp2300 (nextPc stkStep stk replay)
open Found.Pnp2302 (fin)
open Found.Pnp2352 (WF wf_next)

def stkO (p : List Ins) (r : Nat) : Nat -> List Bool -> List (Option Bool) -> Option (Nat × List Bool)
  | pc, s, [] => some (pc, s)
  | pc, s, o :: t => match stkStep r (nthI p pc) s o with
    | none => none
    | some s' => stkO p r (nextPc (nthI p pc) pc o) s' t

theorem stkO_cons (p : List Ins) (r pc : Nat) (s s' : List Bool) (o : Option Bool) (t : List (Option Bool))
    (h : stkStep r (nthI p pc) s o = some s') : stkO p r pc s (o :: t) = stkO p r (nextPc (nthI p pc) pc o) s' t := by
  show (match stkStep r (nthI p pc) s o with
    | none => none
    | some s' => stkO p r (nextPc (nthI p pc) pc o) s' t) = _
  rw [h]

theorem stkO_some (p : List Ins) (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool) (pf : Nat)
    (sf : List Bool), stkO p r pc s t = some (pf, sf) ->
    stk p r pc s t = true /\ pf = replay p pc t /\ sf = fin p r pc s t
  | [], pc, s, pf, sf, h => by
    cases h
    exact And.intro rfl (And.intro rfl rfl)
  | o :: t, pc, s, pf, sf, h => by
    cases hs : stkStep r (nthI p pc) s o with
    | none =>
      have h2 : stkO p r pc s (o :: t) = none := by
        show (match stkStep r (nthI p pc) s o with
          | none => none
          | some s' => stkO p r (nextPc (nthI p pc) pc o) s' t) = none
        rw [hs]
      rw [h2] at h
      cases h
    | some s' =>
      rw [stkO_cons p r pc s s' o t hs] at h
      have ih := stkO_some p r t _ s' pf sf h
      refine And.intro ?_ (And.intro ih.2.1 ?_)
      · show (match stkStep r (nthI p pc) s o with
          | none => false
          | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = true
        rw [hs]
        exact ih.1
      · show sf = (match stkStep r (nthI p pc) s o with
          | none => s
          | some s' => fin p r (nextPc (nthI p pc) pc o) s' t)
        rw [hs]
        exact ih.2.2

theorem stkO_none (p : List Ins) (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool),
    stkO p r pc s t = none -> stk p r pc s t = false
  | [], _, _, h => by cases h
  | o :: t, pc, s, h => by
    show (match stkStep r (nthI p pc) s o with
      | none => false
      | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = false
    cases hs : stkStep r (nthI p pc) s o with
    | none => rfl
    | some s' =>
      rw [stkO_cons p r pc s s' o t hs] at h
      exact stkO_none p r t _ s' h

theorem stkO_le (p : List Ins) (hw : WF p) (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool)
    (pf : Nat) (sf : List Bool), pc <= p.length -> stkO p r pc s t = some (pf, sf) -> pf <= p.length
  | [], pc, s, pf, sf, hpc, h => by
    cases h
    exact hpc
  | o :: t, pc, s, pf, sf, hpc, h => by
    cases hs : stkStep r (nthI p pc) s o with
    | none =>
      have h2 : stkO p r pc s (o :: t) = none := by
        show (match stkStep r (nthI p pc) s o with
          | none => none
          | some s' => stkO p r (nextPc (nthI p pc) pc o) s' t) = none
        rw [hs]
      rw [h2] at h
      cases h
    | some s' =>
      rw [stkO_cons p r pc s s' o t hs] at h
      exact stkO_le p hw r t _ s' pf sf (wf_next p hw pc hpc o) h

end Found.Pnp2357
#print axioms Found.Pnp2357.stkO
#print axioms Found.Pnp2357.stkO_cons
#print axioms Found.Pnp2357.stkO_some
#print axioms Found.Pnp2357.stkO_none
#print axioms Found.Pnp2357.stkO_le
