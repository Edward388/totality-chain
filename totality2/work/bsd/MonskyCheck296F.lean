/-
  bsd/MonskyCheck296F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 59001 ≤ n ≤ 59200, the lists of
  bsd/MonskyCheck296, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero296F   s₂(n) = 0 for every n in zeroList
    sel_pos296F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck296F
open MonskyCheck MonskyFast

def zeroList : List Nat := [59002, 59011, 59026, 59033, 59035, 59042, 59051, 59066, 59073, 59081, 59082, 59083, 59090, 59091, 59097, 59098, 59099, 59106, 59107, 59114, 59115, 59123, 59145, 59146, 59147, 59154, 59161, 59162, 59163, 59170, 59178, 59186, 59194]
def posList : List (Nat × Nat) := [(59001, 2), (59003, 2), (59005, 3), (59006, 1), (59007, 1), (59009, 2), (59010, 2), (59014, 1), (59015, 1), (59017, 2), (59018, 2), (59019, 2), (59021, 1), (59023, 1), (59027, 2), (59029, 1), (59030, 1), (59034, 2), (59037, 1), (59038, 1), (59039, 1), (59041, 2), (59043, 2), (59046, 1), (59047, 1), (59053, 1), (59054, 1), (59055, 1), (59057, 4), (59059, 2), (59061, 1), (59062, 1), (59063, 1), (59065, 2), (59069, 1), (59070, 1), (59071, 1), (59074, 2), (59077, 1), (59078, 1), (59079, 1), (59086, 1), (59087, 3), (59089, 2), (59093, 1), (59095, 1), (59101, 1), (59102, 1), (59105, 2), (59109, 1), (59110, 1), (59111, 1), (59113, 2), (59117, 1), (59118, 1), (59119, 1), (59122, 2), (59126, 1), (59127, 1), (59129, 2), (59131, 2), (59133, 1), (59134, 1), (59135, 1), (59137, 2), (59138, 2), (59141, 1), (59142, 1), (59149, 1), (59151, 1), (59153, 2), (59155, 2), (59158, 3), (59159, 1), (59165, 1), (59167, 1), (59171, 2), (59173, 1), (59174, 1), (59179, 2), (59181, 1), (59182, 1), (59183, 1), (59185, 2), (59187, 2), (59189, 3), (59190, 1), (59191, 1), (59195, 2), (59197, 1), (59198, 1), (59199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero296F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos296F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck296F

#print axioms MonskyCheck296F.sel_zero296F
#print axioms MonskyCheck296F.sel_pos296F
