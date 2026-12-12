/-
  T330 piece 805. found/Pnp805 -- one indexed read of a log record (route (a)-2, route R1: the
  simulator's read of bit j of the record of step t, with a binary position register).

  nthS xs k is string k of the input tuple, and strAt reads its bits (strAt_nthS). If string k
  is the log string encLog w lg T and the position register holds t (w + 2) + j with t < T and
  j < w + 2, one read step goes to the target chosen by bit j of the record of step t and keeps
  every register (irun1_record).
    * nthS; strAt_nthS, irun1_record.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp799
import found.Pnp796

namespace Found.Pnp805

open Found.Pnp774 (IIns inthI binV bitAt strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encEv encLog)
open Found.Pnp796 (bitAt_log)
open Found.Pnp799 (IRuns bsel3 irun1_rdx)

def nthS : List (List Bool) -> Nat -> Option (List Bool)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthS xs k

theorem strAt_nthS : forall (xs : List (List Bool)) (k : Nat) (s : List Bool), nthS xs k = some s ->
    forall i, strAt xs k i = bitAt s i
  | [], _, s, h, _ => by
    have h0 : (none : Option (List Bool)) = some s := h
    cases h0
  | x :: _, 0, s, h, i => by
    have e : x = s := Option.some.inj h
    rw [← e]
    rfl
  | _ :: xs, k + 1, s, h, i => strAt_nthS xs k s h i

theorem irun1_record (xs : List (List Bool)) (q : List IIns) (o0 k i e z o : Nat)
    (h : inthI q o0 = some (.rdx k i e z o)) (w : Nat) (lg : Nat -> Ev) (T t j : Nat)
    (hk : nthS xs k = some (encLog w lg T)) (ht : t < T) (hj : j < w + 2)
    (x : Nat -> List Bool) (hx : binV (x i) = t * (w + 2) + j) :
    IRuns xs q 1 o0 x (bsel3 (bitAt (encEv w (lg t)) j) e z o) x := by
  have r := irun1_rdx xs q o0 k i e z o h x
  rw [strAt_nthS xs k _ hk, hx, bitAt_log w lg t j T ht hj] at r
  exact r

end Found.Pnp805

#print axioms Found.Pnp805.strAt_nthS
#print axioms Found.Pnp805.irun1_record
