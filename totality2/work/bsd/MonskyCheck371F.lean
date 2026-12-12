/-
  bsd/MonskyCheck371F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 74001 ≤ n ≤ 74200, the lists of
  bsd/MonskyCheck371, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero371F   s₂(n) = 0 for every n in zeroList
    sel_pos371F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck371F
open MonskyCheck MonskyFast

def zeroList : List Nat := [74002, 74010, 74019, 74026, 74027, 74035, 74041, 74042, 74049, 74051, 74058, 74066, 74073, 74082, 74089, 74099, 74121, 74122, 74123, 74129, 74131, 74145, 74146, 74147, 74154, 74162, 74163, 74170, 74171, 74179, 74193]
def posList : List (Nat × Nat) := [(74001, 2), (74003, 2), (74006, 1), (74009, 2), (74011, 2), (74013, 1), (74014, 1), (74015, 1), (74017, 2), (74018, 2), (74021, 1), (74023, 1), (74029, 1), (74030, 1), (74031, 1), (74033, 2), (74037, 1), (74038, 1), (74045, 1), (74046, 1), (74047, 1), (74053, 1), (74054, 1), (74055, 1), (74057, 2), (74059, 2), (74062, 1), (74063, 1), (74065, 2), (74067, 2), (74069, 1), (74071, 1), (74074, 2), (74077, 1), (74078, 1), (74081, 2), (74083, 2), (74085, 1), (74086, 1), (74087, 1), (74090, 2), (74091, 2), (74093, 1), (74094, 1), (74095, 1), (74098, 2), (74101, 1), (74102, 3), (74103, 1), (74105, 2), (74107, 2), (74109, 3), (74110, 1), (74111, 1), (74113, 2), (74114, 2), (74117, 3), (74118, 1), (74119, 1), (74126, 1), (74127, 1), (74130, 2), (74134, 1), (74135, 1), (74138, 2), (74139, 2), (74141, 1), (74143, 1), (74149, 1), (74153, 2), (74155, 2), (74157, 1), (74158, 1), (74159, 1), (74161, 2), (74165, 1), (74166, 3), (74167, 1), (74174, 1), (74177, 2), (74181, 3), (74182, 1), (74183, 1), (74185, 2), (74189, 1), (74190, 1), (74194, 2), (74195, 2), (74197, 1), (74198, 1), (74199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero371F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos371F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck371F

#print axioms MonskyCheck371F.sel_zero371F
#print axioms MonskyCheck371F.sel_pos371F
