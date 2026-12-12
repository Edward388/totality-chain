/-
  bsd/MonskyCheck231F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 46001 ≤ n ≤ 46200, the lists of
  bsd/MonskyCheck231, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero231F   s₂(n) = 0 for every n in zeroList
    sel_pos231F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck231F
open MonskyCheck MonskyFast

def zeroList : List Nat := [46003, 46009, 46010, 46027, 46042, 46051, 46057, 46058, 46059, 46074, 46090, 46091, 46099, 46106, 46113, 46115, 46122, 46129, 46130, 46131, 46139, 46146, 46147, 46155, 46163, 46171, 46178, 46187, 46194]
def posList : List (Nat × Nat) := [(46001, 2), (46002, 2), (46005, 1), (46006, 1), (46007, 1), (46013, 3), (46014, 1), (46015, 1), (46018, 2), (46019, 2), (46021, 1), (46022, 1), (46029, 1), (46030, 1), (46031, 3), (46033, 2), (46034, 2), (46037, 1), (46038, 1), (46039, 3), (46041, 2), (46043, 2), (46045, 3), (46046, 1), (46047, 1), (46049, 2), (46054, 1), (46055, 1), (46061, 1), (46063, 1), (46065, 2), (46066, 2), (46067, 2), (46069, 1), (46070, 1), (46073, 2), (46077, 1), (46078, 1), (46079, 1), (46081, 2), (46082, 2), (46083, 2), (46085, 1), (46086, 3), (46087, 3), (46093, 1), (46094, 1), (46095, 1), (46097, 2), (46102, 1), (46103, 1), (46105, 2), (46110, 3), (46111, 1), (46114, 2), (46117, 1), (46118, 1), (46119, 1), (46121, 2), (46123, 2), (46126, 1), (46127, 3), (46133, 1), (46135, 1), (46138, 2), (46141, 1), (46142, 1), (46145, 2), (46149, 1), (46151, 1), (46153, 2), (46154, 2), (46157, 1), (46159, 3), (46162, 2), (46165, 1), (46166, 1), (46167, 1), (46169, 4), (46173, 1), (46174, 1), (46177, 2), (46181, 1), (46182, 1), (46183, 1), (46185, 2), (46186, 2), (46189, 1), (46190, 1), (46191, 1), (46193, 2), (46195, 2), (46198, 1), (46199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero231F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos231F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck231F

#print axioms MonskyCheck231F.sel_zero231F
#print axioms MonskyCheck231F.sel_pos231F
