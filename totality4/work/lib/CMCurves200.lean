/-
  lib/CMCurves200.lean — T46 shared library (G2249, for agent1 T48): the CM pattern of lib/CMCurves for the six
  class-number-one CM curves extended to all primes 60 < p < 200 (inert ⇒ aₚ = 0, split ⇒ aₚ² + db² = 4p).
  One theorem per curve and block of eight primes (heavy: checked on Kamiak).
  Lean 4 core only, decided, no axioms.
-/
import lib.CMCurves

namespace LibCMCurves200
open LibCMCurves

def allCMl (d : Nat) (c : W) (l : List Nat) : Bool := l.all (fun p => decide (p = d) || cmB d c p)

set_option maxHeartbeats 0 in
theorem cm7_0 : allCMl 7 c7 [61, 67, 71, 73, 79, 83, 89, 97] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm7_1 : allCMl 7 c7 [101, 103, 107, 109, 113, 127, 131, 137] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm7_2 : allCMl 7 c7 [139, 149, 151, 157, 163, 167, 173, 179] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm7_3 : allCMl 7 c7 [181, 191, 193, 197, 199] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm11_0 : allCMl 11 c11 [61, 67, 71, 73, 79, 83, 89, 97] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm11_1 : allCMl 11 c11 [101, 103, 107, 109, 113, 127, 131, 137] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm11_2 : allCMl 11 c11 [139, 149, 151, 157, 163, 167, 173, 179] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm11_3 : allCMl 11 c11 [181, 191, 193, 197, 199] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm19_0 : allCMl 19 c19 [61, 67, 71, 73, 79, 83, 89, 97] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm19_1 : allCMl 19 c19 [101, 103, 107, 109, 113, 127, 131, 137] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm19_2 : allCMl 19 c19 [139, 149, 151, 157, 163, 167, 173, 179] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm19_3 : allCMl 19 c19 [181, 191, 193, 197, 199] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm43_0 : allCMl 43 c43 [61, 67, 71, 73, 79, 83, 89, 97] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm43_1 : allCMl 43 c43 [101, 103, 107, 109, 113, 127, 131, 137] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm43_2 : allCMl 43 c43 [139, 149, 151, 157, 163, 167, 173, 179] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm43_3 : allCMl 43 c43 [181, 191, 193, 197, 199] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm67_0 : allCMl 67 c67 [61, 67, 71, 73, 79, 83, 89, 97] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm67_1 : allCMl 67 c67 [101, 103, 107, 109, 113, 127, 131, 137] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm67_2 : allCMl 67 c67 [139, 149, 151, 157, 163, 167, 173, 179] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm67_3 : allCMl 67 c67 [181, 191, 193, 197, 199] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm163_0 : allCMl 163 c163 [61, 67, 71, 73, 79, 83, 89, 97] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm163_1 : allCMl 163 c163 [101, 103, 107, 109, 113, 127, 131, 137] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm163_2 : allCMl 163 c163 [139, 149, 151, 157, 163, 167, 173, 179] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cm163_3 : allCMl 163 c163 [181, 191, 193, 197, 199] = true := by decide +kernel

/-- **CM pattern for the six class-number-one CM curves** at all primes 60 < p < 200. -/
theorem cm_all200 : allCMl 7 c7 [61, 67, 71, 73, 79, 83, 89, 97] = true ∧
    allCMl 7 c7 [101, 103, 107, 109, 113, 127, 131, 137] = true ∧
    allCMl 7 c7 [139, 149, 151, 157, 163, 167, 173, 179] = true ∧
    allCMl 7 c7 [181, 191, 193, 197, 199] = true ∧
    allCMl 11 c11 [61, 67, 71, 73, 79, 83, 89, 97] = true ∧
    allCMl 11 c11 [101, 103, 107, 109, 113, 127, 131, 137] = true ∧
    allCMl 11 c11 [139, 149, 151, 157, 163, 167, 173, 179] = true ∧
    allCMl 11 c11 [181, 191, 193, 197, 199] = true ∧
    allCMl 19 c19 [61, 67, 71, 73, 79, 83, 89, 97] = true ∧
    allCMl 19 c19 [101, 103, 107, 109, 113, 127, 131, 137] = true ∧
    allCMl 19 c19 [139, 149, 151, 157, 163, 167, 173, 179] = true ∧
    allCMl 19 c19 [181, 191, 193, 197, 199] = true ∧
    allCMl 43 c43 [61, 67, 71, 73, 79, 83, 89, 97] = true ∧
    allCMl 43 c43 [101, 103, 107, 109, 113, 127, 131, 137] = true ∧
    allCMl 43 c43 [139, 149, 151, 157, 163, 167, 173, 179] = true ∧
    allCMl 43 c43 [181, 191, 193, 197, 199] = true ∧
    allCMl 67 c67 [61, 67, 71, 73, 79, 83, 89, 97] = true ∧
    allCMl 67 c67 [101, 103, 107, 109, 113, 127, 131, 137] = true ∧
    allCMl 67 c67 [139, 149, 151, 157, 163, 167, 173, 179] = true ∧
    allCMl 67 c67 [181, 191, 193, 197, 199] = true ∧
    allCMl 163 c163 [61, 67, 71, 73, 79, 83, 89, 97] = true ∧
    allCMl 163 c163 [101, 103, 107, 109, 113, 127, 131, 137] = true ∧
    allCMl 163 c163 [139, 149, 151, 157, 163, 167, 173, 179] = true ∧
    allCMl 163 c163 [181, 191, 193, 197, 199] = true :=
  ⟨cm7_0, cm7_1, cm7_2, cm7_3, cm11_0, cm11_1, cm11_2, cm11_3, cm19_0, cm19_1, cm19_2, cm19_3, cm43_0, cm43_1, cm43_2, cm43_3, cm67_0, cm67_1, cm67_2, cm67_3, cm163_0, cm163_1, cm163_2, cm163_3⟩

end LibCMCurves200

#print axioms LibCMCurves200.cm_all200

#print axioms LibCMCurves200.cm7_0
#print axioms LibCMCurves200.cm7_1
#print axioms LibCMCurves200.cm7_2
#print axioms LibCMCurves200.cm7_3
#print axioms LibCMCurves200.cm11_0
#print axioms LibCMCurves200.cm11_1
#print axioms LibCMCurves200.cm11_2
#print axioms LibCMCurves200.cm11_3
#print axioms LibCMCurves200.cm19_0
#print axioms LibCMCurves200.cm19_1
#print axioms LibCMCurves200.cm19_2
#print axioms LibCMCurves200.cm19_3
#print axioms LibCMCurves200.cm43_0
#print axioms LibCMCurves200.cm43_1
#print axioms LibCMCurves200.cm43_2
#print axioms LibCMCurves200.cm43_3
#print axioms LibCMCurves200.cm67_0
#print axioms LibCMCurves200.cm67_1
#print axioms LibCMCurves200.cm67_2
#print axioms LibCMCurves200.cm67_3
#print axioms LibCMCurves200.cm163_0
#print axioms LibCMCurves200.cm163_1
#print axioms LibCMCurves200.cm163_2
#print axioms LibCMCurves200.cm163_3
