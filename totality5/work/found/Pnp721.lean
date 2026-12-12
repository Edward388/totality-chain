/-
  T330 piece 721. found/Pnp721 -- the closing frame of the PPST argument on register machines
  (route (a)-2, step (ix): which three facts give NTIME_RM(t) != DTIME_RM(t)).

  Three facts close the argument (ppst_frame):
    * speed-up: every language decided in time t has a two-quantifier definition in time s;
    * collapse: if nondeterministic time equals deterministic time (at the scales involved), every
      two-quantifier language of time s is decided in time u;
    * hierarchy: some language is decided in time t but not in time u.
  Under the collapse hypothesis these three contradict each other, so nondeterministic time is not
  deterministic time. In PPST, s = t / log* t from the segregator (step (vii), open here), u stays
  below t because the collapse costs only constant factors at linear time, and the hierarchy is the
  deterministic time hierarchy. The frame is stated for the classes of Pnp720.
    * ppst_frame.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp720

namespace Found.Pnp721

open Found.Pnp720 (InDT InNT InS2T)

/-- Speed-up, collapse and hierarchy are incompatible: the collapse fails. -/
theorem ppst_frame (t s u : Nat -> Nat) (Coll : Prop)
    (hsp : forall L, InDT t L -> InS2T s L)
    (hco : Coll -> forall L, InS2T s L -> InDT u L)
    (hhi : Exists fun L => InDT t L /\ Not (InDT u L)) : Not Coll := fun hc => by
  obtain ⟨L, h1, h2⟩ := hhi
  exact h2 (hco hc L (hsp L h1))

end Found.Pnp721

#print axioms Found.Pnp721.ppst_frame
