/-
  bsd/MonskyCheck476F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 95001 ≤ n ≤ 95200, the lists of
  bsd/MonskyCheck476, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero476F   s₂(n) = 0 for every n in zeroList
    sel_pos476F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck476F
open MonskyCheck MonskyFast

def zeroList : List Nat := [95001, 95002, 95003, 95010, 95019, 95027, 95051, 95057, 95066, 95082, 95083, 95097, 95105, 95107, 95113, 95115, 95129, 95131, 95145, 95154, 95162, 95163, 95169, 95171, 95178, 95179, 95194]
def posList : List (Nat × Nat) := [(95005, 3), (95006, 1), (95007, 1), (95009, 2), (95014, 1), (95015, 1), (95017, 2), (95018, 4), (95021, 1), (95023, 1), (95026, 2), (95029, 1), (95030, 1), (95034, 4), (95035, 2), (95037, 1), (95038, 1), (95039, 3), (95041, 2), (95042, 2), (95043, 2), (95045, 3), (95046, 3), (95047, 3), (95053, 3), (95054, 1), (95055, 1), (95059, 2), (95061, 1), (95062, 1), (95063, 1), (95065, 2), (95069, 1), (95070, 3), (95071, 1), (95073, 2), (95074, 2), (95077, 1), (95078, 3), (95079, 1), (95086, 1), (95087, 1), (95089, 2), (95090, 2), (95091, 2), (95093, 1), (95095, 3), (95098, 2), (95099, 2), (95101, 1), (95102, 1), (95110, 1), (95111, 1), (95114, 2), (95117, 1), (95118, 1), (95119, 1), (95122, 2), (95123, 2), (95126, 1), (95127, 1), (95133, 1), (95134, 1), (95135, 1), (95137, 2), (95138, 2), (95141, 3), (95142, 1), (95143, 1), (95146, 2), (95149, 1), (95151, 1), (95153, 2), (95155, 2), (95159, 1), (95161, 2), (95165, 1), (95167, 1), (95170, 2), (95173, 1), (95174, 1), (95177, 2), (95181, 1), (95182, 1), (95183, 1), (95185, 2), (95186, 2), (95187, 2), (95189, 1), (95190, 1), (95191, 1), (95195, 4), (95197, 1), (95198, 1), (95199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero476F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos476F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck476F

#print axioms MonskyCheck476F.sel_zero476F
#print axioms MonskyCheck476F.sel_pos476F
