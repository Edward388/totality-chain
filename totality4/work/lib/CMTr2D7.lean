/-
  lib/CMTr2D7.lean — T46 shared library (G2491, for agent1 T48): the Frobenius traces of the CM curve of conductor
  7² (lib/CMCurves.c7) equal the normalized Hecke coefficients aZ(p) for every prime 60 < p < 200, p ≠ 7
  (one decided theorem per prime: the single decision over all primes ran out of memory).
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.CMTrace2

set_option maxHeartbeats 0

namespace LibCMTr2D7
open LibASum LibCMCurves

theorem tr61 : apW c7 61 = (aS 0 6 61).1 := by decide +kernel
theorem tr67 : apW c7 67 = (aS 0 6 67).1 := by decide +kernel
theorem tr71 : apW c7 71 = (aS 0 6 71).1 := by decide +kernel
theorem tr73 : apW c7 73 = (aS 0 6 73).1 := by decide +kernel
theorem tr79 : apW c7 79 = (aS 0 6 79).1 := by decide +kernel
theorem tr83 : apW c7 83 = (aS 0 6 83).1 := by decide +kernel
theorem tr89 : apW c7 89 = (aS 0 6 89).1 := by decide +kernel
theorem tr97 : apW c7 97 = (aS 0 6 97).1 := by decide +kernel
theorem tr101 : apW c7 101 = (aS 0 6 101).1 := by decide +kernel
theorem tr103 : apW c7 103 = (aS 0 6 103).1 := by decide +kernel
theorem tr107 : apW c7 107 = (aS 0 6 107).1 := by decide +kernel
theorem tr109 : apW c7 109 = (aS 0 6 109).1 := by decide +kernel
theorem tr113 : apW c7 113 = (aS 0 6 113).1 := by decide +kernel
theorem tr127 : apW c7 127 = (aS 0 6 127).1 := by decide +kernel
theorem tr131 : apW c7 131 = (aS 0 6 131).1 := by decide +kernel
theorem tr137 : apW c7 137 = (aS 0 6 137).1 := by decide +kernel
theorem tr139 : apW c7 139 = (aS 0 6 139).1 := by decide +kernel
theorem tr149 : apW c7 149 = (aS 0 6 149).1 := by decide +kernel
theorem tr151 : apW c7 151 = (aS 0 6 151).1 := by decide +kernel
theorem tr157 : apW c7 157 = (aS 0 6 157).1 := by decide +kernel
theorem tr163 : apW c7 163 = (aS 0 6 163).1 := by decide +kernel
theorem tr167 : apW c7 167 = (aS 0 6 167).1 := by decide +kernel
theorem tr173 : apW c7 173 = (aS 0 6 173).1 := by decide +kernel
theorem tr179 : apW c7 179 = (aS 0 6 179).1 := by decide +kernel
theorem tr181 : apW c7 181 = (aS 0 6 181).1 := by decide +kernel
theorem tr191 : apW c7 191 = (aS 0 6 191).1 := by decide +kernel
theorem tr193 : apW c7 193 = (aS 0 6 193).1 := by decide +kernel
theorem tr197 : apW c7 197 = (aS 0 6 197).1 := by decide +kernel
theorem tr199 : apW c7 199 = (aS 0 6 199).1 := by decide +kernel

end LibCMTr2D7

#print axioms LibCMTr2D7.tr61
#print axioms LibCMTr2D7.tr67
#print axioms LibCMTr2D7.tr71
#print axioms LibCMTr2D7.tr73
#print axioms LibCMTr2D7.tr79
#print axioms LibCMTr2D7.tr83
#print axioms LibCMTr2D7.tr89
#print axioms LibCMTr2D7.tr97
#print axioms LibCMTr2D7.tr101
#print axioms LibCMTr2D7.tr103
#print axioms LibCMTr2D7.tr107
#print axioms LibCMTr2D7.tr109
#print axioms LibCMTr2D7.tr113
#print axioms LibCMTr2D7.tr127
#print axioms LibCMTr2D7.tr131
#print axioms LibCMTr2D7.tr137
#print axioms LibCMTr2D7.tr139
#print axioms LibCMTr2D7.tr149
#print axioms LibCMTr2D7.tr151
#print axioms LibCMTr2D7.tr157
#print axioms LibCMTr2D7.tr163
#print axioms LibCMTr2D7.tr167
#print axioms LibCMTr2D7.tr173
#print axioms LibCMTr2D7.tr179
#print axioms LibCMTr2D7.tr181
#print axioms LibCMTr2D7.tr191
#print axioms LibCMTr2D7.tr193
#print axioms LibCMTr2D7.tr197
#print axioms LibCMTr2D7.tr199
