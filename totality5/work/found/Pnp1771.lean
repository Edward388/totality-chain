/-
  T330 piece 1771. found/Pnp1771 -- the goal cell of block 0 needs no witness list (route (a)-2,
  PNP_MAP note 91 progress 421, completeness step H7-a): block 0 has no claimed predecessors
  (prP k C 0 = [], Pnp1287), so its value from any witness list is the fixed value
  v0 = (g 0 if J 0, else F 0 []) and the predecessor values are []. The goal cell Qc 0 (Pnp1285) through
  every witness list is then the single check Z0 on v0 (qc0_of): J 0 -> g 0 = F 0 [], the next
  skeleton H 1 is v0's skeleton part when 0 < N, and v0 is accepted when N = 0. Z0 is what the
  block-0 component H7 of the checker has to verify (one direct block run from the start
  configuration, PNP_MAP note 91 progress 419).

  v0, Z0, qc0_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1285
import found.Pnp1287

namespace Found.Pnp1771

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1287 (prP)

/-- The value of block 0, which no witness list changes. -/
def v0 (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (g : Nat -> V2) : V2 :=
  match J 0 with
  | true => g 0
  | false => F 0 []

/-- The check of block 0. -/
def Z0 (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (g : Nat -> V2) (H : Nat -> List (Prod Nat Nat))
    (Acc : V2 -> Bool) (N : Nat) : Prop :=
  (J 0 = true -> g 0 = F 0 []) /\ (0 < N -> H 1 = (v0 F J g).2) /\ (0 = N -> Acc (v0 F J g) = true)

theorem qc0_of (d : V2) (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (F : Nat -> List V2 -> V2)
    (J : Nat -> Bool) (g : Nat -> V2) (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N B : Nat)
    (hz : Z0 F J g H Acc N) :
    forall w : List (Prod Nat V2), w.length <= B -> Cons d (prP k C) F J g w -> CovW (prP k C) J w 0 ->
      Qc F J g H Acc N 0 (valW d (prP k C) F J g w 0) (look (vw d J g w) (prP k C 0)) := by
  intro w _ _ _
  have hv : valW d (prP k C) F J g w 0 = v0 F J g := by
    show (match J 0 with | true => g 0 | false => F 0 (look (vw d J g w) (prP k C 0))) = v0 F J g
    rfl
  rw [hv]
  exact hz

end Found.Pnp1771

#print axioms Found.Pnp1771.qc0_of
