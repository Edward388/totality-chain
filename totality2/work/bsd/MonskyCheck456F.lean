/-
  bsd/MonskyCheck456F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 91001 ≤ n ≤ 91200, the lists of
  bsd/MonskyCheck456, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero456F   s₂(n) = 0 for every n in zeroList
    sel_pos456F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck456F
open MonskyCheck MonskyFast

def zeroList : List Nat := [91002, 91010, 91019, 91027, 91041, 91043, 91051, 91057, 91058, 91066, 91074, 91082, 91090, 91099, 91105, 91114, 91115, 91122, 91123, 91130, 91137, 91139, 91146, 91162, 91163, 91171, 91178, 91194, 91195]
def posList : List (Nat × Nat) := [(91001, 4), (91003, 2), (91005, 1), (91006, 1), (91007, 3), (91009, 2), (91011, 2), (91013, 1), (91014, 1), (91015, 1), (91018, 2), (91021, 1), (91022, 3), (91023, 1), (91029, 1), (91030, 1), (91031, 1), (91033, 2), (91034, 2), (91037, 1), (91038, 1), (91039, 1), (91045, 1), (91046, 1), (91047, 1), (91049, 2), (91054, 1), (91055, 1), (91059, 2), (91061, 1), (91063, 1), (91065, 2), (91067, 2), (91069, 1), (91070, 1), (91073, 2), (91077, 1), (91078, 3), (91079, 1), (91081, 2), (91083, 4), (91085, 1), (91086, 1), (91087, 1), (91093, 1), (91094, 1), (91095, 1), (91097, 2), (91101, 1), (91102, 1), (91103, 1), (91106, 2), (91109, 1), (91110, 1), (91111, 1), (91117, 1), (91118, 1), (91119, 1), (91121, 2), (91126, 1), (91127, 1), (91129, 2), (91131, 2), (91133, 3), (91135, 1), (91138, 2), (91141, 1), (91142, 1), (91145, 2), (91147, 2), (91149, 1), (91151, 1), (91153, 2), (91154, 2), (91155, 2), (91157, 1), (91158, 3), (91159, 1), (91165, 1), (91166, 1), (91167, 1), (91169, 2), (91173, 1), (91174, 1), (91177, 4), (91181, 1), (91182, 1), (91183, 1), (91185, 2), (91186, 2), (91187, 2), (91190, 1), (91191, 1), (91193, 2), (91198, 1), (91199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero456F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos456F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck456F

#print axioms MonskyCheck456F.sel_zero456F
#print axioms MonskyCheck456F.sel_pos456F
