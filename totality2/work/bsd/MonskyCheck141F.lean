/-
  bsd/MonskyCheck141F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 28001 ≤ n ≤ 28200, the lists of
  bsd/MonskyCheck141, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero141F   s₂(n) = 0 for every n in zeroList
    sel_pos141F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck141F
open MonskyCheck MonskyFast

def zeroList : List Nat := [28002, 28003, 28019, 28027, 28034, 28043, 28051, 28058, 28059, 28073, 28082, 28083, 28099, 28113, 28115, 28122, 28123, 28131, 28137, 28138, 28139, 28146, 28147, 28155, 28163, 28171, 28177, 28187, 28194]
def posList : List (Nat × Nat) := [(28001, 2), (28005, 1), (28006, 3), (28007, 3), (28009, 2), (28010, 2), (28011, 2), (28013, 1), (28014, 1), (28015, 1), (28018, 2), (28021, 1), (28022, 1), (28023, 1), (28029, 1), (28030, 1), (28031, 1), (28038, 1), (28039, 1), (28041, 2), (28042, 2), (28045, 3), (28046, 1), (28047, 1), (28049, 2), (28055, 1), (28057, 2), (28061, 1), (28063, 1), (28065, 2), (28066, 2), (28067, 4), (28069, 1), (28070, 3), (28074, 2), (28078, 1), (28079, 1), (28081, 2), (28085, 1), (28086, 1), (28087, 1), (28091, 2), (28093, 3), (28094, 1), (28095, 1), (28097, 2), (28101, 1), (28102, 1), (28103, 1), (28105, 2), (28106, 2), (28109, 1), (28110, 1), (28111, 1), (28114, 2), (28117, 1), (28118, 1), (28119, 1), (28121, 2), (28127, 1), (28129, 2), (28130, 2), (28133, 1), (28135, 1), (28141, 1), (28142, 1), (28145, 2), (28149, 1), (28151, 1), (28153, 2), (28154, 2), (28157, 3), (28159, 1), (28162, 2), (28165, 1), (28166, 1), (28167, 1), (28169, 4), (28173, 1), (28174, 1), (28178, 2), (28181, 1), (28182, 1), (28183, 1), (28185, 2), (28186, 2), (28189, 1), (28190, 1), (28191, 1), (28195, 2), (28198, 1), (28199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero141F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos141F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck141F

#print axioms MonskyCheck141F.sel_zero141F
#print axioms MonskyCheck141F.sel_pos141F
