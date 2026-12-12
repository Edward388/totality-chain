/-
  T323. found/RootQuant -- quantization: the frame of the Euclidean lattice path integral,
  on the measure of T320 (found/RootMeasure).

    * configurations: the field on a finite lattice, numbered 0 .. M-1;
    * weight: a positive number per configuration (the discrete exp(-S));
    * partition function Z: the measure of all configurations; expectation <O>: the pair
      (integral of O, Z), i.e. integral of O divided by Z;
    * <1> = 1 and <O1 + O2> = <O1> + <O2> (from the running sum);
    * an instance: Z2 lattice gauge theory on one plaquette (four links, 16
      configurations; weight 2 if the plaquette product is +1, else 1): Z = 24, and a
      gauge transformation at a site (flipping its two links) changes neither the weight
      of any configuration nor Z.
  The Yang-Mills ladder of the third window (continuum limit, mass gap) is not repeated
  here; it is linked from the section text.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.RootMeasure

namespace Found.RootQuant

open Found.RootMeasure

/-- The partition function: the measure of all configurations 0 .. M-1. -/
def Z (w : Nat -> Nat) (M : Nat) : Nat := integral w (fun _ => 1) M

/-- The expectation of an observable, as (integral of O, Z). -/
def expect (w : Nat -> Nat) (M : Nat) (O : Nat -> Nat) : Nat × Nat := (integral w O M, Z w M)

/-- <1> = 1. -/
theorem expect_one (w : Nat -> Nat) (M : Nat) : (expect w M (fun _ => 1)).1 = (expect w M (fun _ => 1)).2 := rfl

/-- Linearity: <O1 + O2> = <O1> + <O2> (same denominator Z). -/
theorem expect_add (w : Nat -> Nat) (M : Nat) (O1 O2 : Nat -> Nat) :
    (expect w M (fun c => O1 c + O2 c)).1 = (expect w M O1).1 + (expect w M O2).1 := by
  show runsum (fun n => w n * (O1 n + O2 n)) M = runsum (fun n => w n * O1 n) M + runsum (fun n => w n * O2 n) M
  rw [(runsum_add (fun n => w n * O1 n) (fun n => w n * O2 n) M).symm]
  apply runsum_congr
  intro n
  exact Nat.mul_add (w n) (O1 n) (O2 n)

/-! ## Z2 gauge theory on one plaquette -/

/-- Link k (0..3) of configuration c: its k-th binary digit. -/
def link (c k : Nat) : Nat := (c / 2 ^ k) % 2

/-- The plaquette product, as a parity: 0 for +1, 1 for -1. -/
def plaq (c : Nat) : Nat := (link c 0 + link c 1 + link c 2 + link c 3) % 2

/-- Weight 2 for plaquette +1, weight 1 for -1. -/
def wZ2 (c : Nat) : Nat := 2 - plaq c

/-- All configurations below n pass the test p. -/
def allBelow (p : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

/-- A gauge transformation at the site shared by links 0 and 3: flip both links. -/
def flip03 (c : Nat) : Nat :=
  (1 - link c 0) + 2 * link c 1 + 4 * link c 2 + 8 * (1 - link c 3)

theorem Z_plaquette : Z wZ2 16 = 24 := rfl

/-- The gauge transformation keeps every configuration's weight. -/
theorem weight_gauge_invariant : allBelow (fun c => wZ2 (flip03 c) == wZ2 c) 16 = true := rfl

/-- ... and the partition function. -/
theorem Z_gauge_invariant : Z (fun c => wZ2 (flip03 c)) 16 = Z wZ2 16 := rfl

/-- <plaquette sign is +1> = 16 / 24 = 2/3. -/
theorem expect_plaq_plus : expect wZ2 16 (fun c => 1 - plaq c) = (16, 24) := rfl

end Found.RootQuant

#print axioms Found.RootQuant.expect_one
#print axioms Found.RootQuant.expect_add
#print axioms Found.RootQuant.Z_plaquette
#print axioms Found.RootQuant.weight_gauge_invariant
#print axioms Found.RootQuant.Z_gauge_invariant
#print axioms Found.RootQuant.expect_plaq_plus
