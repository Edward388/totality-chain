/-
  lib/CMTr2D67.lean — T46 shared library (G2491, for agent1 T48): the Frobenius traces of the CM curve of conductor
  67² (lib/CMCurves.c67) equal the normalized Hecke coefficients aZ(p) for every prime 60 < p < 200, p ≠ 67
  (one decided theorem per prime: the single decision over all primes ran out of memory).
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.CMTrace2

set_option maxHeartbeats 0

namespace LibCMTr2D67
open LibASum LibCMCurves

theorem tr61 : apW c67 61 = (aS 15 66 61).1 := by decide +kernel
theorem tr71 : apW c67 71 = (aS 15 66 71).1 := by decide +kernel
theorem tr73 : apW c67 73 = (aS 15 66 73).1 := by decide +kernel
theorem tr79 : apW c67 79 = (aS 15 66 79).1 := by decide +kernel
theorem tr83 : apW c67 83 = (aS 15 66 83).1 := by decide +kernel
theorem tr89 : apW c67 89 = (aS 15 66 89).1 := by decide +kernel
theorem tr97 : apW c67 97 = (aS 15 66 97).1 := by decide +kernel
theorem tr101 : apW c67 101 = (aS 15 66 101).1 := by decide +kernel
theorem tr103 : apW c67 103 = (aS 15 66 103).1 := by decide +kernel
theorem tr107 : apW c67 107 = (aS 15 66 107).1 := by decide +kernel
theorem tr109 : apW c67 109 = (aS 15 66 109).1 := by decide +kernel
theorem tr113 : apW c67 113 = (aS 15 66 113).1 := by decide +kernel
theorem tr127 : apW c67 127 = (aS 15 66 127).1 := by decide +kernel
theorem tr131 : apW c67 131 = (aS 15 66 131).1 := by decide +kernel
theorem tr137 : apW c67 137 = (aS 15 66 137).1 := by decide +kernel
theorem tr139 : apW c67 139 = (aS 15 66 139).1 := by decide +kernel
theorem tr149 : apW c67 149 = (aS 15 66 149).1 := by decide +kernel
theorem tr151 : apW c67 151 = (aS 15 66 151).1 := by decide +kernel
theorem tr157 : apW c67 157 = (aS 15 66 157).1 := by decide +kernel
theorem tr163 : apW c67 163 = (aS 15 66 163).1 := by decide +kernel
theorem tr167 : apW c67 167 = (aS 15 66 167).1 := by decide +kernel
theorem tr173 : apW c67 173 = (aS 15 66 173).1 := by decide +kernel
theorem tr179 : apW c67 179 = (aS 15 66 179).1 := by decide +kernel
theorem tr181 : apW c67 181 = (aS 15 66 181).1 := by decide +kernel
theorem tr191 : apW c67 191 = (aS 15 66 191).1 := by decide +kernel
theorem tr193 : apW c67 193 = (aS 15 66 193).1 := by decide +kernel
theorem tr197 : apW c67 197 = (aS 15 66 197).1 := by decide +kernel
theorem tr199 : apW c67 199 = (aS 15 66 199).1 := by decide +kernel

end LibCMTr2D67

#print axioms LibCMTr2D67.tr61
#print axioms LibCMTr2D67.tr71
#print axioms LibCMTr2D67.tr73
#print axioms LibCMTr2D67.tr79
#print axioms LibCMTr2D67.tr83
#print axioms LibCMTr2D67.tr89
#print axioms LibCMTr2D67.tr97
#print axioms LibCMTr2D67.tr101
#print axioms LibCMTr2D67.tr103
#print axioms LibCMTr2D67.tr107
#print axioms LibCMTr2D67.tr109
#print axioms LibCMTr2D67.tr113
#print axioms LibCMTr2D67.tr127
#print axioms LibCMTr2D67.tr131
#print axioms LibCMTr2D67.tr137
#print axioms LibCMTr2D67.tr139
#print axioms LibCMTr2D67.tr149
#print axioms LibCMTr2D67.tr151
#print axioms LibCMTr2D67.tr157
#print axioms LibCMTr2D67.tr163
#print axioms LibCMTr2D67.tr167
#print axioms LibCMTr2D67.tr173
#print axioms LibCMTr2D67.tr179
#print axioms LibCMTr2D67.tr181
#print axioms LibCMTr2D67.tr191
#print axioms LibCMTr2D67.tr193
#print axioms LibCMTr2D67.tr197
#print axioms LibCMTr2D67.tr199
