/-
  T330 piece 969. found/Pnp969 -- the pc checks as one condition (route (a)-2, route R1: with the
  accepting place H of the simulated program kept inside the program (a self jump at H), every
  record of an honest log is at a place; then the range stage and the pc stage together check
  exactly that every record 0, ..., T is at a place and every transition t -> t + 1, t < T, is the
  next pc for the instruction fetched by inthI, the form used in run_iff_passes, Pnp829).

  inth_at: P = p1 ++ ins :: p2 gives inthI P |p1| = some ins. TrAll lg P T: every transition below
  T follows inthI. valid_iff: Valid lg P w (T + 1) holds iff every record up to T is InP and
  TrAll lg P T.
    * TrAll; inth_at, valid_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp961
import found.Pnp903

namespace Found.Pnp969

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp885 (Valid)
open Found.Pnp961 (InP)

def TrAll (lg : Nat -> Ev) (P : List IIns) (T : Nat) : Prop :=
  forall t, t < T -> (lg (t + 1)).pc = nextPc (lg t).pc (lg t).out (inthI P (lg t).pc)

theorem inth_at (p1 : List IIns) (ins : IIns) (p2 : List IIns) : inthI (p1 ++ ins :: p2) p1.length = some ins := by
  rw [Found.Pnp903.inthI_appR]
  rfl

theorem valid_iff (lg : Nat -> Ev) (P : List IIns) (w T : Nat) :
    Valid lg P w (T + 1) <-> (forall t, t < T + 1 -> InP lg P w t) /\ TrAll lg P T := by
  refine ⟨fun hV => ⟨fun t ht => ?_, fun t ht => ?_⟩, fun h s hs => ?_⟩
  · obtain ⟨p1, ins, p2, mm, a, b, c, d, _⟩ := hV t ht
    exact ⟨p1, ins, p2, mm, a, b, c, d⟩
  · obtain ⟨p1, ins, p2, mm, a, b, _, _, f⟩ := hV t (Nat.lt_succ_of_lt ht)
    rw [f (Nat.succ_lt_succ ht), b, a, inth_at]
  · obtain ⟨p1, ins, p2, mm, a, b, c, d⟩ := h.1 s hs
    refine ⟨p1, ins, p2, mm, a, b, c, d, fun hs1 => ?_⟩
    have e := h.2 s (Nat.lt_of_succ_lt_succ hs1)
    rw [e, b, a, inth_at]

end Found.Pnp969

#print axioms Found.Pnp969.inth_at
#print axioms Found.Pnp969.valid_iff
