/-
  bsd/MonskyCheck851F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 170001 ≤ n ≤ 170200, the lists of
  bsd/MonskyCheck851, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero851F   s₂(n) = 0 for every n in zeroList
    sel_pos851F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck851F
open MonskyCheck MonskyFast

def zeroList : List Nat := [170003, 170011, 170034, 170035, 170042, 170043, 170049, 170058, 170066, 170067, 170074, 170083, 170090, 170099, 170106, 170113, 170114, 170122, 170123, 170137, 170169, 170170, 170178, 170179, 170186, 170193, 170194]
def posList : List (Nat × Nat) := [(170002, 2), (170006, 1), (170007, 1), (170009, 2), (170013, 1), (170015, 1), (170017, 4), (170018, 2), (170021, 1), (170022, 3), (170023, 1), (170026, 2), (170027, 2), (170029, 1), (170033, 4), (170038, 1), (170039, 1), (170041, 2), (170045, 3), (170047, 1), (170051, 2), (170053, 3), (170054, 1), (170057, 2), (170059, 2), (170061, 1), (170062, 1), (170063, 1), (170065, 2), (170069, 1), (170070, 1), (170071, 1), (170077, 3), (170078, 1), (170081, 2), (170085, 1), (170086, 1), (170087, 3), (170089, 2), (170094, 1), (170095, 1), (170098, 2), (170101, 1), (170102, 1), (170103, 1), (170105, 2), (170107, 2), (170110, 1), (170111, 1), (170115, 2), (170117, 1), (170119, 1), (170121, 2), (170129, 2), (170130, 2), (170131, 2), (170133, 1), (170134, 1), (170135, 1), (170138, 2), (170139, 2), (170141, 1), (170142, 1), (170143, 1), (170146, 2), (170147, 2), (170149, 3), (170151, 1), (170153, 4), (170155, 2), (170157, 1), (170158, 1), (170159, 1), (170161, 2), (170162, 2), (170165, 1), (170166, 1), (170167, 1), (170171, 2), (170173, 1), (170174, 1), (170182, 1), (170185, 2), (170187, 2), (170189, 1), (170191, 1), (170195, 2), (170197, 1), (170198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero851F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos851F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck851F

#print axioms MonskyCheck851F.sel_zero851F
#print axioms MonskyCheck851F.sel_pos851F
