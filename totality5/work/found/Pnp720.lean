/-
  T330 piece 720. found/Pnp720 -- register machine time classes with explicit time functions and the
  two-quantifier class (route (a)-2, step (viii): the classes of the PPST argument at linear scale).

  The classes P_RM, NP_RM of Owf4 use polynomial expressions; the PPST argument compares time t with
  time o(t), so here the time is any function t : Nat -> Nat. DecT D t L: on every x the program D
  halts within t |x| steps (as in Owf4.DecRM) with output L x. NT t L: some verifier decided in time
  t accepts exactly with a certificate of length <= t |x|. S2T t L: some verifier decided in time t
  and certificate bound t gives L x = exists w1, for all w2 (two blocks of the certificate). Proved:
  decT_mono (more time is allowed) and nt_s2 (a verifier V2 that ignores w2 and agrees with V on
  w1 turns a nondeterministic definition into a two-quantifier one).
    * DecT, InDT, InNT, InS2T; decT_mono, nt_s2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf4

namespace Found.Pnp720

open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR)
open Found.Owf4 (outBit)
open Found.Pnp4 (enc)

/-- D decides L within t |x| steps. -/
def DecT (D : List Ins) (t : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  forall x, Exists fun N => Exists fun y => N <= t x.length /\ Runs D N 0 (inpR x) D.length y /\
    Inside D N (Found.Pnp20.Cfg.mk 0 (inpR x)) /\ outBit (y 16) = L x

def InDT (t : Nat -> Nat) (L : List Bool -> Bool) : Prop := Exists fun D => DecT D t L

/-- Nondeterministic time t: certificates of length at most t |x|, verifier time t on the pair. -/
def InNT (t : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => InDT t V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= t x.length /\ V (enc x w) = true

/-- Two quantifiers: exists w1, for all w2, both of length at most t |x|. -/
def InS2T (t : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => InDT t V /\
    forall x, L x = true <-> Exists fun w1 : List Bool => w1.length <= t x.length /\
      forall w2 : List Bool, w2.length <= t x.length -> V (enc x (enc w1 w2)) = true

theorem decT_mono (D : List Ins) (t t' : Nat -> Nat) (L : List Bool -> Bool) (h : forall n, t n <= t' n)
    (hd : DecT D t L) : DecT D t' L := fun x => by
  obtain ⟨N, y, hN, hr⟩ := hd x
  exact ⟨N, y, Nat.le_trans hN (h x.length), hr⟩

/-- A nondeterministic verifier V gives a two-quantifier one V2 that ignores w2. -/
theorem nt_s2 (t : Nat -> Nat) (L V : List Bool -> Bool)
    (hx : forall x, L x = true <-> Exists fun w : List Bool => w.length <= t x.length /\ V (enc x w) = true)
    (V2 : List Bool -> Bool) (hV2 : InDT t V2) (h2 : forall x w1 w2, V2 (enc x (enc w1 w2)) = V (enc x w1)) :
    InS2T t L := by
  refine ⟨V2, hV2, fun x => ⟨fun hl => ?_, fun hr => ?_⟩⟩
  · obtain ⟨w, hw, hv⟩ := (hx x).mp hl
    exact ⟨w, hw, fun w2 _ => by rw [h2]; exact hv⟩
  · obtain ⟨w1, hw1, ha⟩ := hr
    refine (hx x).mpr ⟨w1, hw1, ?_⟩
    have q := ha [] (Nat.zero_le _)
    rw [h2] at q
    exact q

end Found.Pnp720

#print axioms Found.Pnp720.decT_mono
#print axioms Found.Pnp720.nt_s2
