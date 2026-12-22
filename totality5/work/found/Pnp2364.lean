/-
  T330 piece 2364. found/Pnp2364 -- the end stack of a register check is short (cell 3, step (S0')).

  A pass of the replay verifier clears the end stack sf of the checked register before the next pass, which costs
  |sf| + 1 steps. step_len: one step of the register check (stkStep, Pnp2300) grows the stack by at most one bit.
  fin_len: when stkO (Pnp2357) returns some (pf, sf), the end stack has length at most |s| + |t|.
    * sel_len, pop_len, step_len, fin_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2363
import lib.Semi

namespace Found.Pnp2364

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp2300 (nextPc stkStep)
open Found.Pnp2349 (selS)
open Found.Pnp2350 (popRes)
open Found.Pnp2352 (push_spec pop_spec)
open Found.Pnp2357 (stkO stkO_cons)

theorem sel_len (c b : Bool) (s : List Bool) : (selS c b s).length <= s.length + 1 := by
  cases c with
  | true => exact Nat.le_refl _
  | false => exact Nat.le_succ _

theorem pop_len : forall (c : Bool) (o : Option Bool) (s s' : List Bool), popRes c o s = some s' -> s'.length <= s.length
  | false, _, s, s', h => by cases h; exact Nat.le_refl _
  | true, none, [], s', h => by cases h; exact Nat.le_refl _
  | true, none, _ :: _, _, h => by cases h
  | true, some false, [], _, h => by cases h
  | true, some false, false :: s, s', h => by cases h; exact Nat.le_succ _
  | true, some false, true :: _, _, h => by cases h
  | true, some true, [], _, h => by cases h
  | true, some true, true :: s, s', h => by cases h; exact Nat.le_succ _
  | true, some true, false :: _, _, h => by cases h

theorem step_len (r : Nat) (i : Option Ins) (s s' : List Bool) (o : Option Bool) (h : stkStep r i s o = some s') :
    s'.length <= s.length + 1 := by
  cases i with
  | none => cases h; exact Nat.le_succ _
  | some i =>
    cases i with
    | push r0 b =>
      rw [push_spec] at h
      cases h
      exact sel_len _ _ _
    | pop r0 e z w =>
      rw [pop_spec] at h
      exact Nat.le_trans (pop_len _ _ _ _ h) (Nat.le_succ _)
    | jmp l => cases h; exact Nat.le_succ _

theorem fin_len (p : List Ins) (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool) (pf : Nat)
    (sf : List Bool), stkO p r pc s t = some (pf, sf) -> sf.length <= s.length + t.length
  | [], pc, s, pf, sf, h => by
    cases h
    exact Nat.le_refl _
  | e :: t, pc, s, pf, sf, h => by
    cases hs : stkStep r (nthI p pc) s e with
    | none =>
      have h2 : stkO p r pc s (e :: t) = none := by
        show (match stkStep r (nthI p pc) s e with
          | none => none
          | some s' => stkO p r (nextPc (nthI p pc) pc e) s' t) = none
        rw [hs]
      rw [h2] at h
      cases h
    | some s' =>
      rw [stkO_cons p r pc s s' e t hs] at h
      have a := fin_len p r t _ s' pf sf h
      have b := Nat.add_le_add_right (step_len r _ s s' e hs) t.length
      have q : s.length + 1 + t.length = s.length + (t.length + 1) := by lib_nat
      rw [q] at b
      exact Nat.le_trans a b

end Found.Pnp2364
#print axioms Found.Pnp2364.sel_len
#print axioms Found.Pnp2364.pop_len
#print axioms Found.Pnp2364.step_len
#print axioms Found.Pnp2364.fin_len
