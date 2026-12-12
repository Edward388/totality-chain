/-
  lib/CMTr2D11.lean — T46 shared library (G2491, for agent1 T48): the Frobenius traces of the CM curve of conductor
  11² (lib/CMCurves.c11) equal the normalized Hecke coefficients aZ(p) for every prime 60 < p < 200, p ≠ 11
  (one decided theorem per prime: the single decision over all primes ran out of memory).
  Lean 4 core only, decided computations (Kamiak), no axioms.
-/
import lib.CMTrace2

set_option maxHeartbeats 0

namespace LibCMTr2D11
open LibASum LibCMCurves

theorem tr61 : apW c11 61 = (aS 1 10 61).1 := by decide +kernel
theorem tr67 : apW c11 67 = (aS 1 10 67).1 := by decide +kernel
theorem tr71 : apW c11 71 = (aS 1 10 71).1 := by decide +kernel
theorem tr73 : apW c11 73 = (aS 1 10 73).1 := by decide +kernel
theorem tr79 : apW c11 79 = (aS 1 10 79).1 := by decide +kernel
theorem tr83 : apW c11 83 = (aS 1 10 83).1 := by decide +kernel
theorem tr89 : apW c11 89 = (aS 1 10 89).1 := by decide +kernel
theorem tr97 : apW c11 97 = (aS 1 10 97).1 := by decide +kernel
theorem tr101 : apW c11 101 = (aS 1 10 101).1 := by decide +kernel
theorem tr103 : apW c11 103 = (aS 1 10 103).1 := by decide +kernel
theorem tr107 : apW c11 107 = (aS 1 10 107).1 := by decide +kernel
theorem tr109 : apW c11 109 = (aS 1 10 109).1 := by decide +kernel
theorem tr113 : apW c11 113 = (aS 1 10 113).1 := by decide +kernel
theorem tr127 : apW c11 127 = (aS 1 10 127).1 := by decide +kernel
theorem tr131 : apW c11 131 = (aS 1 10 131).1 := by decide +kernel
theorem tr137 : apW c11 137 = (aS 1 10 137).1 := by decide +kernel
theorem tr139 : apW c11 139 = (aS 1 10 139).1 := by decide +kernel
theorem tr149 : apW c11 149 = (aS 1 10 149).1 := by decide +kernel
theorem tr151 : apW c11 151 = (aS 1 10 151).1 := by decide +kernel
theorem tr157 : apW c11 157 = (aS 1 10 157).1 := by decide +kernel
theorem tr163 : apW c11 163 = (aS 1 10 163).1 := by decide +kernel
theorem tr167 : apW c11 167 = (aS 1 10 167).1 := by decide +kernel
theorem tr173 : apW c11 173 = (aS 1 10 173).1 := by decide +kernel
theorem tr179 : apW c11 179 = (aS 1 10 179).1 := by decide +kernel
theorem tr181 : apW c11 181 = (aS 1 10 181).1 := by decide +kernel
theorem tr191 : apW c11 191 = (aS 1 10 191).1 := by decide +kernel
theorem tr193 : apW c11 193 = (aS 1 10 193).1 := by decide +kernel
theorem tr197 : apW c11 197 = (aS 1 10 197).1 := by decide +kernel
theorem tr199 : apW c11 199 = (aS 1 10 199).1 := by decide +kernel

end LibCMTr2D11

#print axioms LibCMTr2D11.tr61
#print axioms LibCMTr2D11.tr67
#print axioms LibCMTr2D11.tr71
#print axioms LibCMTr2D11.tr73
#print axioms LibCMTr2D11.tr79
#print axioms LibCMTr2D11.tr83
#print axioms LibCMTr2D11.tr89
#print axioms LibCMTr2D11.tr97
#print axioms LibCMTr2D11.tr101
#print axioms LibCMTr2D11.tr103
#print axioms LibCMTr2D11.tr107
#print axioms LibCMTr2D11.tr109
#print axioms LibCMTr2D11.tr113
#print axioms LibCMTr2D11.tr127
#print axioms LibCMTr2D11.tr131
#print axioms LibCMTr2D11.tr137
#print axioms LibCMTr2D11.tr139
#print axioms LibCMTr2D11.tr149
#print axioms LibCMTr2D11.tr151
#print axioms LibCMTr2D11.tr157
#print axioms LibCMTr2D11.tr163
#print axioms LibCMTr2D11.tr167
#print axioms LibCMTr2D11.tr173
#print axioms LibCMTr2D11.tr179
#print axioms LibCMTr2D11.tr181
#print axioms LibCMTr2D11.tr191
#print axioms LibCMTr2D11.tr193
#print axioms LibCMTr2D11.tr197
#print axioms LibCMTr2D11.tr199
