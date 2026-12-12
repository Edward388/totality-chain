/-
  bsd/MonskyCheck236F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 47001 ≤ n ≤ 47200, the lists of
  bsd/MonskyCheck236, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero236F   s₂(n) = 0 for every n in zeroList
    sel_pos236F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck236F
open MonskyCheck MonskyFast

def zeroList : List Nat := [47001, 47002, 47011, 47018, 47042, 47049, 47051, 47058, 47059, 47067, 47082, 47091, 47098, 47113, 47114, 47121, 47123, 47131, 47139, 47145, 47146, 47147, 47162, 47171, 47179, 47193]
def posList : List (Nat × Nat) := [(47003, 2), (47005, 1), (47006, 1), (47009, 2), (47010, 2), (47013, 1), (47014, 3), (47015, 1), (47017, 2), (47019, 2), (47021, 3), (47022, 1), (47023, 1), (47026, 2), (47027, 2), (47029, 1), (47030, 1), (47031, 1), (47033, 2), (47035, 2), (47037, 1), (47038, 1), (47039, 3), (47041, 2), (47046, 1), (47047, 1), (47053, 1), (47054, 3), (47055, 1), (47057, 2), (47062, 1), (47063, 1), (47065, 2), (47066, 2), (47071, 1), (47073, 2), (47074, 2), (47077, 1), (47078, 1), (47083, 2), (47085, 1), (47086, 1), (47087, 1), (47090, 2), (47093, 1), (47094, 3), (47095, 1), (47099, 2), (47101, 1), (47102, 1), (47103, 1), (47105, 2), (47109, 1), (47110, 1), (47111, 1), (47117, 1), (47118, 1), (47119, 1), (47122, 2), (47126, 1), (47127, 1), (47129, 2), (47130, 2), (47134, 1), (47135, 1), (47137, 2), (47141, 3), (47143, 1), (47149, 1), (47153, 2), (47154, 2), (47155, 2), (47157, 1), (47158, 3), (47159, 1), (47161, 2), (47163, 2), (47165, 1), (47166, 1), (47167, 1), (47170, 2), (47173, 1), (47174, 1), (47177, 2), (47181, 1), (47182, 1), (47183, 1), (47185, 2), (47186, 2), (47189, 1), (47191, 1), (47194, 2), (47195, 2), (47197, 3), (47198, 1), (47199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero236F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos236F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck236F

#print axioms MonskyCheck236F.sel_zero236F
#print axioms MonskyCheck236F.sel_pos236F
