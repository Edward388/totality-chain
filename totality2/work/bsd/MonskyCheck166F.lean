/-
  bsd/MonskyCheck166F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 33001 ≤ n ≤ 33200, the lists of
  bsd/MonskyCheck166, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero166F   s₂(n) = 0 for every n in zeroList
    sel_pos166F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck166F
open MonskyCheck MonskyFast

def zeroList : List Nat := [33002, 33009, 33010, 33018, 33027, 33034, 33035, 33042, 33043, 33059, 33081, 33082, 33083, 33090, 33091, 33098, 33099, 33105, 33107, 33115, 33121, 33130, 33139, 33145, 33146, 33162, 33171, 33177, 33178, 33179, 33186, 33193, 33194, 33195]
def posList : List (Nat × Nat) := [(33001, 2), (33005, 1), (33006, 1), (33007, 1), (33011, 2), (33013, 1), (33014, 3), (33015, 1), (33017, 2), (33019, 2), (33022, 1), (33023, 1), (33029, 1), (33031, 1), (33037, 1), (33038, 1), (33041, 2), (33045, 1), (33046, 1), (33047, 1), (33049, 2), (33051, 2), (33053, 1), (33054, 1), (33055, 1), (33058, 2), (33061, 1), (33062, 1), (33063, 1), (33065, 2), (33067, 2), (33069, 1), (33070, 1), (33071, 1), (33073, 2), (33074, 2), (33077, 3), (33078, 1), (33079, 1), (33085, 1), (33086, 3), (33087, 1), (33089, 2), (33094, 1), (33095, 1), (33097, 2), (33101, 1), (33103, 3), (33106, 2), (33109, 1), (33110, 1), (33113, 2), (33114, 2), (33117, 3), (33118, 1), (33119, 1), (33122, 2), (33123, 2), (33126, 3), (33127, 1), (33131, 2), (33133, 1), (33134, 1), (33137, 2), (33141, 1), (33142, 3), (33143, 1), (33149, 1), (33151, 1), (33153, 2), (33155, 2), (33157, 1), (33158, 3), (33159, 1), (33161, 2), (33163, 2), (33166, 3), (33167, 3), (33169, 2), (33170, 2), (33181, 1), (33182, 3), (33185, 2), (33187, 2), (33189, 1), (33190, 1), (33191, 1), (33197, 3), (33198, 1), (33199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero166F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos166F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck166F

#print axioms MonskyCheck166F.sel_zero166F
#print axioms MonskyCheck166F.sel_pos166F
