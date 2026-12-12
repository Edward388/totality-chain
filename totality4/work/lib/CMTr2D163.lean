/-
  lib/CMTr2D163.lean — T46 shared library (G2491, for agent1 T48): the Frobenius traces of the CM curve of conductor
  163² (lib/CMCurves.c163) equal the normalized Hecke coefficients aZ(p) for every prime 60 < p < 200, p ≠ 163
  (one decided theorem per prime: the single decision over all primes ran out of memory).
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.CMTrace2

set_option maxHeartbeats 0

namespace LibCMTr2D163
open LibASum LibCMCurves

theorem tr61 : apW c163 61 = (aS 39 162 61).1 := by decide +kernel
theorem tr67 : apW c163 67 = (aS 39 162 67).1 := by decide +kernel
theorem tr71 : apW c163 71 = (aS 39 162 71).1 := by decide +kernel
theorem tr73 : apW c163 73 = (aS 39 162 73).1 := by decide +kernel
theorem tr79 : apW c163 79 = (aS 39 162 79).1 := by decide +kernel
theorem tr83 : apW c163 83 = (aS 39 162 83).1 := by decide +kernel
theorem tr89 : apW c163 89 = (aS 39 162 89).1 := by decide +kernel
theorem tr97 : apW c163 97 = (aS 39 162 97).1 := by decide +kernel
theorem tr101 : apW c163 101 = (aS 39 162 101).1 := by decide +kernel
theorem tr103 : apW c163 103 = (aS 39 162 103).1 := by decide +kernel
theorem tr107 : apW c163 107 = (aS 39 162 107).1 := by decide +kernel
theorem tr109 : apW c163 109 = (aS 39 162 109).1 := by decide +kernel
theorem tr113 : apW c163 113 = (aS 39 162 113).1 := by decide +kernel
theorem tr127 : apW c163 127 = (aS 39 162 127).1 := by decide +kernel
theorem tr131 : apW c163 131 = (aS 39 162 131).1 := by decide +kernel
theorem tr137 : apW c163 137 = (aS 39 162 137).1 := by decide +kernel
theorem tr139 : apW c163 139 = (aS 39 162 139).1 := by decide +kernel
theorem tr149 : apW c163 149 = (aS 39 162 149).1 := by decide +kernel
theorem tr151 : apW c163 151 = (aS 39 162 151).1 := by decide +kernel
theorem tr157 : apW c163 157 = (aS 39 162 157).1 := by decide +kernel
theorem tr167 : apW c163 167 = (aS 39 162 167).1 := by decide +kernel
theorem tr173 : apW c163 173 = (aS 39 162 173).1 := by decide +kernel
theorem tr179 : apW c163 179 = (aS 39 162 179).1 := by decide +kernel
theorem tr181 : apW c163 181 = (aS 39 162 181).1 := by decide +kernel
theorem tr191 : apW c163 191 = (aS 39 162 191).1 := by decide +kernel
theorem tr193 : apW c163 193 = (aS 39 162 193).1 := by decide +kernel
theorem tr197 : apW c163 197 = (aS 39 162 197).1 := by decide +kernel
theorem tr199 : apW c163 199 = (aS 39 162 199).1 := by decide +kernel

end LibCMTr2D163

#print axioms LibCMTr2D163.tr61
#print axioms LibCMTr2D163.tr67
#print axioms LibCMTr2D163.tr71
#print axioms LibCMTr2D163.tr73
#print axioms LibCMTr2D163.tr79
#print axioms LibCMTr2D163.tr83
#print axioms LibCMTr2D163.tr89
#print axioms LibCMTr2D163.tr97
#print axioms LibCMTr2D163.tr101
#print axioms LibCMTr2D163.tr103
#print axioms LibCMTr2D163.tr107
#print axioms LibCMTr2D163.tr109
#print axioms LibCMTr2D163.tr113
#print axioms LibCMTr2D163.tr127
#print axioms LibCMTr2D163.tr131
#print axioms LibCMTr2D163.tr137
#print axioms LibCMTr2D163.tr139
#print axioms LibCMTr2D163.tr149
#print axioms LibCMTr2D163.tr151
#print axioms LibCMTr2D163.tr157
#print axioms LibCMTr2D163.tr167
#print axioms LibCMTr2D163.tr173
#print axioms LibCMTr2D163.tr179
#print axioms LibCMTr2D163.tr181
#print axioms LibCMTr2D163.tr191
#print axioms LibCMTr2D163.tr193
#print axioms LibCMTr2D163.tr197
#print axioms LibCMTr2D163.tr199
