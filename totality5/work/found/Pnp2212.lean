/-
  T330 piece 2212. found/Pnp2212 -- the diagonal language as the class Solv of the 4th-cell frame
  (window 4 AccEwFrame: frame_ew, frame_nqp take Solv as an argument).

  SolvLd A B t: some register program decides a verifier V' of Ld A B (witness length pe B) within
  time e with pe e n <= t n for every n. It is monotone in t (solv_mono: the same program works for a
  larger bound), and it fails at every bound t <= pe A, by the nondeterministic time hierarchy
  (solv_hier, from Pnp268.ntime_hierarchy). So the hierarchy side hH of frame_ew holds for Solv :=
  SolvLd A B and every time bound below pe A (solv_hH).
    * SolvLd, MonoT, solv_mono, solv_hier, solv_hH.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp268

namespace Found.Pnp2212

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp4 (enc)
open Found.Owf4 (DecRM)
open Found.Pnp268 (Ld)

/-- Ld A B has a verifier decided within the time bound t. -/
def SolvLd (A B : PE) (t : Nat -> Nat) : Prop :=
  Exists fun V : List Ins => Exists fun e : PE => Exists fun V' : List Bool -> Bool =>
    (forall n, pe e n <= t n) /\ DecRM V e V' /\
    forall x, Ld A B x = true <-> Exists fun w : List Bool => w.length <= pe B x.length /\ V' (enc x w) = true

/-- Monotonicity in the time bound (the form of window 4's Mono). -/
def MonoT (S : (Nat -> Nat) -> Prop) : Prop :=
  forall t t' : Nat -> Nat, (forall n, t n <= t' n) -> S t -> S t'

theorem solv_mono (A B : PE) : MonoT (SolvLd A B) := fun _ _ htt hs =>
  match hs with
  | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
    Exists.intro V (Exists.intro e (Exists.intro V' (And.intro
      (fun n => Nat.le_trans (hV.1 n) (htt n)) hV.2)))

/-- No verifier of Ld A B is decided within time pe A. -/
theorem solv_hier (A B : PE) : Not (SolvLd A B (pe A)) := fun hs =>
  match hs with
  | Exists.intro V (Exists.intro e (Exists.intro V' hV)) =>
    (Found.Pnp268.ntime_hierarchy A B).2 V e V' hV.1 hV.2.1 hV.2.2

/-- The hierarchy side of the frame: no bound below pe A. -/
theorem solv_hH (A B : PE) (t : Nat -> Nat) (ht : forall n, t n <= pe A n) : Not (SolvLd A B t) :=
  fun hs => solv_hier A B (solv_mono A B t (pe A) ht hs)

end Found.Pnp2212

#print axioms Found.Pnp2212.SolvLd
#print axioms Found.Pnp2212.MonoT
#print axioms Found.Pnp2212.solv_mono
#print axioms Found.Pnp2212.solv_hier
#print axioms Found.Pnp2212.solv_hH
