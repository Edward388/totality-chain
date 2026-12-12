/-
  T330 piece 726. found/Pnp726 -- the PPST argument closed from a speed-up and a hierarchy (route
  (a)-2, step (ix): what remains is exactly the speed-up).

  Collapse at two scales: if nondeterministic time (c', t + 3) is decided in time u and
  nondeterministic time (c, u + 3) is decided in time u2, then every two-quantifier language of time
  t (with the side conditions of Pnp724) is decided in time u2 (s2_to_dt). With a speed-up (every
  language of deterministic time T has such a two-quantifier definition of time t) and a hierarchy
  (some language of time T is not decided in time u2), the two collapses cannot both hold
  (ppst_close). In PPST, t = T / log* T comes from the segregator (open step A2 (vii)), u and u2 are
  constant multiples of t, and the hierarchy separates T from O(T / log* T).
    * s2_to_dt, ppst_close.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp724

namespace Found.Pnp726

open Found.Pnp4 (enc)
open Found.Pnp720 (InDT)
open Found.Pnp724 (NTg S2g s2_to_nt)

/-- Two collapses put a two-quantifier language in deterministic time. -/
theorem s2_to_dt (c c' t u u2 : Nat -> Nat) (L V : List Bool -> Bool) (hS : S2g c t L V)
    (hlong : forall x w1 w2, c x.length < w2.length -> V (enc (enc x w1) w2) = true)
    (hc : forall x w1, w1.length <= c x.length -> c x.length <= c' (enc x w1).length)
    (hcol1 : forall M, NTg c' (fun n => t n + 3) M -> InDT u M)
    (hcol2 : forall M, NTg c (fun n => u n + 3) M -> InDT u2 M) : InDT u2 L :=
  hcol2 L (s2_to_nt c c' t u L V hS hlong hc hcol1)

/-- A speed-up and a hierarchy refute the two collapses. -/
theorem ppst_close (c c' t u u2 T : Nat -> Nat)
    (hsp : forall L, InDT T L -> Exists fun V => S2g c t L V /\
      (forall x w1 w2, c x.length < w2.length -> V (enc (enc x w1) w2) = true))
    (hc : forall x w1, w1.length <= c x.length -> c x.length <= c' (enc x w1).length)
    (hhi : Exists fun L => InDT T L /\ Not (InDT u2 L)) :
    Not ((forall M, NTg c' (fun n => t n + 3) M -> InDT u M) /\
      (forall M, NTg c (fun n => u n + 3) M -> InDT u2 M)) := fun hcol => by
  obtain ⟨L, h1, h2⟩ := hhi
  obtain ⟨V, hS, hlong⟩ := hsp L h1
  exact h2 (s2_to_dt c c' t u u2 L V hS hlong hc hcol.1 hcol.2)

end Found.Pnp726

#print axioms Found.Pnp726.s2_to_dt
#print axioms Found.Pnp726.ppst_close
