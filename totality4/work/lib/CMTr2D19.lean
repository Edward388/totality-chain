/-
  lib/CMTr2D19.lean — T46 shared library (G2491, for agent1 T48): the Frobenius traces of the CM curve of conductor
  19² (lib/CMCurves.c19) equal the normalized Hecke coefficients aZ(p) for every prime 60 < p < 200, p ≠ 19
  (one decided theorem per prime: the single decision over all primes ran out of memory).
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.CMTrace2

set_option maxHeartbeats 0

namespace LibCMTr2D19
open LibASum LibCMCurves

theorem tr61 : apW c19 61 = (aS 3 18 61).1 := by decide +kernel
theorem tr67 : apW c19 67 = (aS 3 18 67).1 := by decide +kernel
theorem tr71 : apW c19 71 = (aS 3 18 71).1 := by decide +kernel
theorem tr73 : apW c19 73 = (aS 3 18 73).1 := by decide +kernel
theorem tr79 : apW c19 79 = (aS 3 18 79).1 := by decide +kernel
theorem tr83 : apW c19 83 = (aS 3 18 83).1 := by decide +kernel
theorem tr89 : apW c19 89 = (aS 3 18 89).1 := by decide +kernel
theorem tr97 : apW c19 97 = (aS 3 18 97).1 := by decide +kernel
theorem tr101 : apW c19 101 = (aS 3 18 101).1 := by decide +kernel
theorem tr103 : apW c19 103 = (aS 3 18 103).1 := by decide +kernel
theorem tr107 : apW c19 107 = (aS 3 18 107).1 := by decide +kernel
theorem tr109 : apW c19 109 = (aS 3 18 109).1 := by decide +kernel
theorem tr113 : apW c19 113 = (aS 3 18 113).1 := by decide +kernel
theorem tr127 : apW c19 127 = (aS 3 18 127).1 := by decide +kernel
theorem tr131 : apW c19 131 = (aS 3 18 131).1 := by decide +kernel
theorem tr137 : apW c19 137 = (aS 3 18 137).1 := by decide +kernel
theorem tr139 : apW c19 139 = (aS 3 18 139).1 := by decide +kernel
theorem tr149 : apW c19 149 = (aS 3 18 149).1 := by decide +kernel
theorem tr151 : apW c19 151 = (aS 3 18 151).1 := by decide +kernel
theorem tr157 : apW c19 157 = (aS 3 18 157).1 := by decide +kernel
theorem tr163 : apW c19 163 = (aS 3 18 163).1 := by decide +kernel
theorem tr167 : apW c19 167 = (aS 3 18 167).1 := by decide +kernel
theorem tr173 : apW c19 173 = (aS 3 18 173).1 := by decide +kernel
theorem tr179 : apW c19 179 = (aS 3 18 179).1 := by decide +kernel
theorem tr181 : apW c19 181 = (aS 3 18 181).1 := by decide +kernel
theorem tr191 : apW c19 191 = (aS 3 18 191).1 := by decide +kernel
theorem tr193 : apW c19 193 = (aS 3 18 193).1 := by decide +kernel
theorem tr197 : apW c19 197 = (aS 3 18 197).1 := by decide +kernel
theorem tr199 : apW c19 199 = (aS 3 18 199).1 := by decide +kernel

end LibCMTr2D19

#print axioms LibCMTr2D19.tr61
#print axioms LibCMTr2D19.tr67
#print axioms LibCMTr2D19.tr71
#print axioms LibCMTr2D19.tr73
#print axioms LibCMTr2D19.tr79
#print axioms LibCMTr2D19.tr83
#print axioms LibCMTr2D19.tr89
#print axioms LibCMTr2D19.tr97
#print axioms LibCMTr2D19.tr101
#print axioms LibCMTr2D19.tr103
#print axioms LibCMTr2D19.tr107
#print axioms LibCMTr2D19.tr109
#print axioms LibCMTr2D19.tr113
#print axioms LibCMTr2D19.tr127
#print axioms LibCMTr2D19.tr131
#print axioms LibCMTr2D19.tr137
#print axioms LibCMTr2D19.tr139
#print axioms LibCMTr2D19.tr149
#print axioms LibCMTr2D19.tr151
#print axioms LibCMTr2D19.tr157
#print axioms LibCMTr2D19.tr163
#print axioms LibCMTr2D19.tr167
#print axioms LibCMTr2D19.tr173
#print axioms LibCMTr2D19.tr179
#print axioms LibCMTr2D19.tr181
#print axioms LibCMTr2D19.tr191
#print axioms LibCMTr2D19.tr193
#print axioms LibCMTr2D19.tr197
#print axioms LibCMTr2D19.tr199
