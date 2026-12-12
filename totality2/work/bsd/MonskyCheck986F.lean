/-
  bsd/MonskyCheck986F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 197001 ≤ n ≤ 197200, the lists of
  bsd/MonskyCheck986, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero986F   s₂(n) = 0 for every n in zeroList
    sel_pos986F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck986F
open MonskyCheck MonskyFast

def zeroList : List Nat := [197002, 197003, 197011, 197018, 197034, 197035, 197042, 197049, 197051, 197058, 197059, 197065, 197066, 197067, 197074, 197083, 197090, 197097, 197114, 197121, 197123, 197130, 197131, 197146, 197147, 197153, 197155, 197162, 197170, 197179, 197186, 197187, 197193, 197194]
def posList : List (Nat × Nat) := [(197006, 3), (197007, 3), (197009, 2), (197013, 1), (197014, 1), (197015, 1), (197017, 2), (197021, 1), (197022, 1), (197023, 1), (197026, 2), (197027, 2), (197030, 3), (197031, 1), (197033, 2), (197038, 1), (197039, 3), (197041, 2), (197043, 2), (197045, 3), (197047, 1), (197053, 3), (197057, 2), (197061, 1), (197062, 1), (197063, 1), (197069, 1), (197070, 1), (197071, 1), (197077, 1), (197079, 1), (197081, 4), (197085, 1), (197086, 1), (197087, 3), (197089, 2), (197093, 3), (197094, 3), (197095, 1), (197099, 2), (197101, 1), (197102, 1), (197103, 1), (197105, 2), (197107, 2), (197110, 1), (197111, 3), (197113, 2), (197115, 2), (197117, 1), (197119, 3), (197122, 2), (197126, 1), (197129, 2), (197133, 1), (197134, 3), (197135, 3), (197137, 2), (197138, 2), (197139, 2), (197141, 1), (197142, 1), (197143, 3), (197149, 1), (197151, 1), (197157, 1), (197158, 1), (197159, 1), (197161, 2), (197165, 1), (197166, 1), (197167, 3), (197169, 2), (197171, 2), (197174, 1), (197177, 2), (197178, 2), (197182, 1), (197183, 1), (197185, 2), (197189, 3), (197191, 1), (197195, 2), (197197, 1), (197198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero986F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos986F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck986F

#print axioms MonskyCheck986F.sel_zero986F
#print axioms MonskyCheck986F.sel_pos986F
