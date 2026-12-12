/-
  bsd/MonskyCheck496F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 99001 ≤ n ≤ 99200, the lists of
  bsd/MonskyCheck496, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero496F   s₂(n) = 0 for every n in zeroList
    sel_pos496F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck496F
open MonskyCheck MonskyFast

def zeroList : List Nat := [99010, 99026, 99042, 99051, 99082, 99083, 99098, 99105, 99114, 99121, 99122, 99123, 99129, 99131, 99139, 99146, 99154, 99155, 99177, 99178, 99186, 99194, 99195]
def posList : List (Nat × Nat) := [(99001, 2), (99002, 2), (99003, 2), (99005, 3), (99006, 1), (99007, 1), (99011, 2), (99013, 1), (99014, 1), (99015, 1), (99017, 2), (99019, 2), (99021, 1), (99022, 1), (99023, 1), (99030, 1), (99031, 1), (99033, 2), (99035, 2), (99037, 1), (99038, 1), (99039, 1), (99041, 2), (99043, 2), (99046, 1), (99047, 1), (99049, 2), (99053, 1), (99055, 1), (99057, 2), (99058, 2), (99059, 2), (99061, 1), (99062, 1), (99065, 2), (99066, 2), (99067, 2), (99069, 1), (99070, 1), (99071, 1), (99073, 2), (99074, 2), (99077, 1), (99079, 1), (99085, 1), (99086, 1), (99087, 1), (99089, 2), (99091, 2), (99093, 1), (99094, 1), (99095, 1), (99097, 4), (99101, 1), (99102, 1), (99103, 1), (99106, 2), (99107, 2), (99109, 1), (99110, 1), (99111, 1), (99113, 2), (99115, 2), (99118, 1), (99119, 1), (99130, 2), (99133, 1), (99134, 1), (99137, 2), (99138, 2), (99141, 1), (99142, 3), (99143, 1), (99145, 2), (99147, 2), (99149, 1), (99151, 1), (99157, 3), (99158, 3), (99159, 1), (99161, 2), (99163, 2), (99165, 1), (99166, 1), (99167, 1), (99169, 2), (99170, 2), (99173, 1), (99174, 1), (99181, 1), (99182, 1), (99183, 1), (99185, 2), (99187, 2), (99190, 1), (99191, 1), (99193, 4), (99197, 1), (99199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero496F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos496F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck496F

#print axioms MonskyCheck496F.sel_zero496F
#print axioms MonskyCheck496F.sel_pos496F
