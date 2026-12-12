/-
  bsd/MonskyCheck116F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 23001 ≤ n ≤ 23200, the lists of
  bsd/MonskyCheck116, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero116F   s₂(n) = 0 for every n in zeroList
    sel_pos116F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck116F
open MonskyCheck MonskyFast

def zeroList : List Nat := [23002, 23003, 23009, 23011, 23018, 23019, 23026, 23027, 23034, 23051, 23059, 23065, 23073, 23074, 23082, 23083, 23089, 23090, 23091, 23097, 23098, 23099, 23106, 23114, 23122, 23131, 23145, 23146, 23147, 23161, 23162, 23163, 23169, 23170, 23171, 23179, 23187, 23194]
def posList : List (Nat × Nat) := [(23001, 2), (23005, 1), (23006, 1), (23007, 1), (23010, 2), (23014, 1), (23015, 1), (23017, 2), (23021, 1), (23023, 1), (23029, 1), (23033, 2), (23035, 2), (23037, 1), (23038, 1), (23039, 1), (23041, 2), (23042, 2), (23043, 2), (23045, 1), (23046, 3), (23047, 1), (23053, 1), (23054, 1), (23055, 1), (23057, 2), (23061, 1), (23062, 1), (23063, 1), (23066, 2), (23069, 1), (23070, 3), (23071, 1), (23077, 1), (23078, 3), (23081, 2), (23086, 1), (23087, 1), (23093, 1), (23095, 3), (23101, 3), (23102, 1), (23105, 2), (23107, 2), (23109, 1), (23110, 1), (23113, 2), (23115, 2), (23117, 1), (23118, 1), (23119, 1), (23123, 2), (23126, 1), (23127, 1), (23129, 2), (23133, 1), (23134, 1), (23135, 1), (23137, 4), (23138, 2), (23141, 3), (23142, 1), (23143, 1), (23149, 1), (23151, 1), (23154, 2), (23155, 2), (23158, 1), (23159, 1), (23165, 3), (23167, 1), (23173, 1), (23174, 1), (23178, 2), (23181, 1), (23182, 1), (23183, 1), (23185, 2), (23186, 2), (23189, 1), (23190, 1), (23191, 3), (23195, 2), (23197, 1), (23198, 1), (23199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero116F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos116F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck116F

#print axioms MonskyCheck116F.sel_zero116F
#print axioms MonskyCheck116F.sel_pos116F
