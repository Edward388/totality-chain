/-
  T330 piece 891. found/Pnp891 -- what the loop checks, in the terms of the run characterization
  (route (a)-2, route R1: the loop of Pnp885 accepts a log exactly when it is Valid; Valid for
  T + 1 records gives the pc part of PcLoc of Pnp823 at every step t < T, which is the local pc
  check in run_iff_passes, Pnp829).

  The instruction of p1 ++ ins :: p2 at |p1| is ins (inthI_mid). If lg is Valid for T + 1 records
  then for every t < T the pc of record t + 1 is nextPc of record t with the instruction of P at
  its pc (valid_next); for lg = lgOf s w this is the first half of PcLoc P s w t (valid_pcloc).
    * inthI_mid, valid_next, valid_pcloc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp885
import found.Pnp829

namespace Found.Pnp891

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp813 (rdPc rdOut)
open Found.Pnp814 (lgOf)
open Found.Pnp885 (Valid)

theorem inthI_mid (ins : IIns) (p2 : List IIns) : forall p1 : List IIns, inthI (p1 ++ ins :: p2) p1.length = some ins
  | [] => rfl
  | _ :: p1 => inthI_mid ins p2 p1

theorem valid_next (lg : Nat -> Ev) (P : List IIns) (w T : Nat) (hV : Valid lg P w (T + 1)) (t : Nat) (ht : t < T) :
    (lg (t + 1)).pc = nextPc (lg t).pc (lg t).out (inthI P (lg t).pc) := by
  obtain ⟨p1, ins, p2, _, hP, hp, _, _, hn⟩ := hV t (Nat.lt_succ_of_lt ht)
  rw [hn (Nat.succ_lt_succ ht), hP, hp, inthI_mid]

theorem valid_pcloc (s : List Bool) (P : List IIns) (w T : Nat) (hV : Valid (lgOf s w) P w (T + 1)) (t : Nat)
    (ht : t < T) : rdPc s w (t + 1) = nextPc (rdPc s w t) (rdOut s w t) (inthI P (rdPc s w t)) :=
  valid_next (lgOf s w) P w T hV t ht

end Found.Pnp891

#print axioms Found.Pnp891.inthI_mid
#print axioms Found.Pnp891.valid_next
#print axioms Found.Pnp891.valid_pcloc
