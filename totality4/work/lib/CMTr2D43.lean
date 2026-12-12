/-
  lib/CMTr2D43.lean — T46 shared library (G2491, for agent1 T48): the Frobenius traces of the CM curve of conductor
  43² (lib/CMCurves.c43) equal the normalized Hecke coefficients aZ(p) for every prime 60 < p < 200, p ≠ 43
  (one decided theorem per prime: the single decision over all primes ran out of memory).
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.CMTrace2

set_option maxHeartbeats 0

namespace LibCMTr2D43
open LibASum LibCMCurves

theorem tr61 : apW c43 61 = (aS 9 42 61).1 := by decide +kernel
theorem tr67 : apW c43 67 = (aS 9 42 67).1 := by decide +kernel
theorem tr71 : apW c43 71 = (aS 9 42 71).1 := by decide +kernel
theorem tr73 : apW c43 73 = (aS 9 42 73).1 := by decide +kernel
theorem tr79 : apW c43 79 = (aS 9 42 79).1 := by decide +kernel
theorem tr83 : apW c43 83 = (aS 9 42 83).1 := by decide +kernel
theorem tr89 : apW c43 89 = (aS 9 42 89).1 := by decide +kernel
theorem tr97 : apW c43 97 = (aS 9 42 97).1 := by decide +kernel
theorem tr101 : apW c43 101 = (aS 9 42 101).1 := by decide +kernel
theorem tr103 : apW c43 103 = (aS 9 42 103).1 := by decide +kernel
theorem tr107 : apW c43 107 = (aS 9 42 107).1 := by decide +kernel
theorem tr109 : apW c43 109 = (aS 9 42 109).1 := by decide +kernel
theorem tr113 : apW c43 113 = (aS 9 42 113).1 := by decide +kernel
theorem tr127 : apW c43 127 = (aS 9 42 127).1 := by decide +kernel
theorem tr131 : apW c43 131 = (aS 9 42 131).1 := by decide +kernel
theorem tr137 : apW c43 137 = (aS 9 42 137).1 := by decide +kernel
theorem tr139 : apW c43 139 = (aS 9 42 139).1 := by decide +kernel
theorem tr149 : apW c43 149 = (aS 9 42 149).1 := by decide +kernel
theorem tr151 : apW c43 151 = (aS 9 42 151).1 := by decide +kernel
theorem tr157 : apW c43 157 = (aS 9 42 157).1 := by decide +kernel
theorem tr163 : apW c43 163 = (aS 9 42 163).1 := by decide +kernel
theorem tr167 : apW c43 167 = (aS 9 42 167).1 := by decide +kernel
theorem tr173 : apW c43 173 = (aS 9 42 173).1 := by decide +kernel
theorem tr179 : apW c43 179 = (aS 9 42 179).1 := by decide +kernel
theorem tr181 : apW c43 181 = (aS 9 42 181).1 := by decide +kernel
theorem tr191 : apW c43 191 = (aS 9 42 191).1 := by decide +kernel
theorem tr193 : apW c43 193 = (aS 9 42 193).1 := by decide +kernel
theorem tr197 : apW c43 197 = (aS 9 42 197).1 := by decide +kernel
theorem tr199 : apW c43 199 = (aS 9 42 199).1 := by decide +kernel

end LibCMTr2D43

#print axioms LibCMTr2D43.tr61
#print axioms LibCMTr2D43.tr67
#print axioms LibCMTr2D43.tr71
#print axioms LibCMTr2D43.tr73
#print axioms LibCMTr2D43.tr79
#print axioms LibCMTr2D43.tr83
#print axioms LibCMTr2D43.tr89
#print axioms LibCMTr2D43.tr97
#print axioms LibCMTr2D43.tr101
#print axioms LibCMTr2D43.tr103
#print axioms LibCMTr2D43.tr107
#print axioms LibCMTr2D43.tr109
#print axioms LibCMTr2D43.tr113
#print axioms LibCMTr2D43.tr127
#print axioms LibCMTr2D43.tr131
#print axioms LibCMTr2D43.tr137
#print axioms LibCMTr2D43.tr139
#print axioms LibCMTr2D43.tr149
#print axioms LibCMTr2D43.tr151
#print axioms LibCMTr2D43.tr157
#print axioms LibCMTr2D43.tr163
#print axioms LibCMTr2D43.tr167
#print axioms LibCMTr2D43.tr173
#print axioms LibCMTr2D43.tr179
#print axioms LibCMTr2D43.tr181
#print axioms LibCMTr2D43.tr191
#print axioms LibCMTr2D43.tr193
#print axioms LibCMTr2D43.tr197
#print axioms LibCMTr2D43.tr199
