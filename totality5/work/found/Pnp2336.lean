/-
  T330 piece 2336. found/Pnp2336 -- nondeterministic time on the many-string indexed model (cell 3, step (S0'): the
  classes of the Cook-form hierarchy; PNP_MAP note 91 progress 992).

  NTI T L: some indexed program p and constants a, c such that L xs is true exactly when for some witness string w of
  length at most a T(tot xs) + c the run of p on xs ++ [w] halts within a T(tot xs) + c steps with output bit true.
  The universal log checker uq of Pnp1095--1127 takes the run log as such a witness, so it is a nondeterministic
  universal checker with linear overhead; the Zak diagonal of (S0') is built over these classes.
    * bnd, Acc, NTI; bnd_mono (the bound grows with T, a and c), acc_mono (acceptance within a bound stays
      acceptance within any larger bound), bnd_le (T n is below the bound for a + 1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1110

namespace Found.Pnp2336

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Owf4 (outBit)
open Found.Pnp774 (IIns irun)
open Found.Pnp778 (emp)
open Found.Pnp1109 (tot)

/-- The bound a T(n) + c. -/
def bnd (T : Nat -> Nat) (a c n : Nat) : Nat := a * T n + c

/-- p accepts xs with witness w within the bound. -/
def Acc (p : List IIns) (B : Nat) (xs : List (List Bool)) (w : List Bool) : Prop :=
  w.length <= B /\ Exists fun N => N <= B /\ p.length <= (irun (xs ++ [w]) p N (Cfg.mk 0 emp)).pc /\
    outBit ((irun (xs ++ [w]) p N (Cfg.mk 0 emp)).regs 16) = true

/-- Nondeterministic time T on the indexed model. -/
def NTI (T : Nat -> Nat) (L : List (List Bool) -> Bool) : Prop :=
  Exists fun p : List IIns => Exists fun a : Nat => Exists fun c : Nat =>
    forall xs : List (List Bool), L xs = true <-> Exists fun w : List Bool => Acc p (bnd T a c (tot xs)) xs w

theorem bnd_mono (T T' : Nat -> Nat) (hT : forall n, T n <= T' n) (a a' c c' : Nat) (ha : a <= a') (hc : c <= c')
    (n : Nat) : bnd T a c n <= bnd T' a' c' n :=
  Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left a (hT n)) (Nat.mul_le_mul_right (T' n) ha)) hc

theorem acc_mono (p : List IIns) (B B' : Nat) (h : B <= B') (xs : List (List Bool)) (w : List Bool)
    (hA : Acc p B xs w) : Acc p B' xs w :=
  match hA with
  | And.intro hw (Exists.intro N hN) =>
    And.intro (Nat.le_trans hw h) (Exists.intro N (And.intro (Nat.le_trans hN.1 h) hN.2))

/-- T n is below the bound with a + 1. -/
theorem bnd_le (T : Nat -> Nat) (a c n : Nat) : T n <= bnd T (a + 1) c n := by
  show T n <= (a + 1) * T n + c
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  rw [Nat.succ_mul]
  exact Nat.le_add_left _ _

end Found.Pnp2336
#print axioms Found.Pnp2336.bnd
#print axioms Found.Pnp2336.Acc
#print axioms Found.Pnp2336.NTI
#print axioms Found.Pnp2336.bnd_mono
#print axioms Found.Pnp2336.acc_mono
#print axioms Found.Pnp2336.bnd_le
