/-
  lib/Quat11Iso57.lean — T46 shared library (G2224, for agent1 T51/G4 (E1b-iii)): the left ideals of norm 5 and 7
  of the level-11 order have the theta series of the class they belong to, r_I(pn) = r₁(n) or r₂(n):
    p = 5 (n = 1 … 6):  the four principal ideals (lib/Quat11IdealsP5 h1, h2, h3, h5) ↦ r₁, the two others (h0, h4) ↦ r₂
                        (B(5) first row 4, 2)
    p = 7 (n = 1 … 4):  the four principal ideals (lib/Quat11IdealsP7 h0, h1, h6, h7) ↦ r₁, the four others ↦ r₂
                        (B(7) first row 4, 4)
  using the proved complete lists of lib/Quat11ThetaP (rI) and lib/Quat11Hecke2 (c1, c2).
  Lean 4 core only, decided counts, no axioms.
-/
import lib.Quat11Iso
import lib.Quat11IdealsP5
import lib.Quat11IdealsP7

namespace LibQuat11Iso57
open LibQuat11Iso

def ns4 : List Nat := [1, 2, 3, 4]

def r1L (l : List Nat) : List Nat := l.map (fun (n : Nat) => LibQuat11Hecke2.c1 (n : Int))
def r2L (l : List Nat) : List Nat := l.map (fun (n : Nat) => LibQuat11Hecke2.c2 (n : Int))

set_option maxHeartbeats 0 in
theorem i5_h1 : ns6.map (thI 4 LibQuat11IdealsP5.h1) = r1L ns6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i5_h2 : ns6.map (thI 4 LibQuat11IdealsP5.h2) = r1L ns6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i5_h3 : ns6.map (thI 4 LibQuat11IdealsP5.h3) = r1L ns6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i5_h5 : ns6.map (thI 4 LibQuat11IdealsP5.h5) = r1L ns6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i5_h0 : ns6.map (thI 4 LibQuat11IdealsP5.h0) = r2L ns6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i5_h4 : ns6.map (thI 4 LibQuat11IdealsP5.h4) = r2L ns6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h0 : ns4.map (thI 6 LibQuat11IdealsP7.h0) = r1L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h1 : ns4.map (thI 6 LibQuat11IdealsP7.h1) = r1L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h6 : ns4.map (thI 6 LibQuat11IdealsP7.h6) = r1L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h7 : ns4.map (thI 6 LibQuat11IdealsP7.h7) = r1L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h2 : ns4.map (thI 6 LibQuat11IdealsP7.h2) = r2L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h3 : ns4.map (thI 6 LibQuat11IdealsP7.h3) = r2L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h4 : ns4.map (thI 6 LibQuat11IdealsP7.h4) = r2L ns4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem i7_h5 : ns4.map (thI 6 LibQuat11IdealsP7.h5) = r2L ns4 := by decide +kernel

/-- **p = 5: theta series of the six ideals of norm 5 are r₁, r₁, r₁, r₁, r₂, r₂.** -/
theorem iso5 : ns6.map (thI 4 LibQuat11IdealsP5.h1) = r1L ns6 ∧ ns6.map (thI 4 LibQuat11IdealsP5.h2) = r1L ns6 ∧
    ns6.map (thI 4 LibQuat11IdealsP5.h3) = r1L ns6 ∧ ns6.map (thI 4 LibQuat11IdealsP5.h5) = r1L ns6 ∧
    ns6.map (thI 4 LibQuat11IdealsP5.h0) = r2L ns6 ∧ ns6.map (thI 4 LibQuat11IdealsP5.h4) = r2L ns6 :=
  ⟨i5_h1, i5_h2, i5_h3, i5_h5, i5_h0, i5_h4⟩

/-- **p = 7: theta series of the eight ideals of norm 7 are r₁ (four principal) and r₂ (four others).** -/
theorem iso7 : ns4.map (thI 6 LibQuat11IdealsP7.h0) = r1L ns4 ∧ ns4.map (thI 6 LibQuat11IdealsP7.h1) = r1L ns4 ∧
    ns4.map (thI 6 LibQuat11IdealsP7.h6) = r1L ns4 ∧ ns4.map (thI 6 LibQuat11IdealsP7.h7) = r1L ns4 ∧
    ns4.map (thI 6 LibQuat11IdealsP7.h2) = r2L ns4 ∧ ns4.map (thI 6 LibQuat11IdealsP7.h3) = r2L ns4 ∧
    ns4.map (thI 6 LibQuat11IdealsP7.h4) = r2L ns4 ∧ ns4.map (thI 6 LibQuat11IdealsP7.h5) = r2L ns4 :=
  ⟨i7_h0, i7_h1, i7_h6, i7_h7, i7_h2, i7_h3, i7_h4, i7_h5⟩

end LibQuat11Iso57

#print axioms LibQuat11Iso57.iso5
#print axioms LibQuat11Iso57.iso7

#print axioms LibQuat11Iso57.i5_h1
#print axioms LibQuat11Iso57.i5_h2
#print axioms LibQuat11Iso57.i5_h3
#print axioms LibQuat11Iso57.i5_h5
#print axioms LibQuat11Iso57.i5_h0
#print axioms LibQuat11Iso57.i5_h4
#print axioms LibQuat11Iso57.i7_h0
#print axioms LibQuat11Iso57.i7_h1
#print axioms LibQuat11Iso57.i7_h6
#print axioms LibQuat11Iso57.i7_h7
#print axioms LibQuat11Iso57.i7_h2
#print axioms LibQuat11Iso57.i7_h3
#print axioms LibQuat11Iso57.i7_h4
#print axioms LibQuat11Iso57.i7_h5
