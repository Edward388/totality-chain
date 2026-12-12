/-
  bsd/MonskyCheck91F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 18001 ≤ n ≤ 18200, the lists of
  bsd/MonskyCheck91, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero91F   s₂(n) = 0 for every n in zeroList
    sel_pos91F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck91F
open MonskyCheck MonskyFast

def zeroList : List Nat := [18003, 18017, 18019, 18026, 18033, 18035, 18043, 18057, 18058, 18059, 18066, 18067, 18073, 18074, 18091, 18105, 18106, 18107, 18113, 18114, 18115, 18122, 18123, 18129, 18131, 18139, 18146, 18177, 18178, 18186, 18187, 18194, 18195]
def posList : List (Nat × Nat) := [(18001, 2), (18002, 2), (18005, 1), (18006, 3), (18007, 1), (18010, 2), (18011, 2), (18013, 1), (18014, 1), (18015, 3), (18021, 1), (18022, 1), (18023, 1), (18030, 3), (18031, 1), (18034, 2), (18037, 1), (18038, 1), (18039, 1), (18041, 2), (18042, 2), (18046, 3), (18047, 1), (18049, 2), (18051, 2), (18053, 1), (18055, 1), (18061, 1), (18062, 1), (18065, 2), (18069, 1), (18070, 1), (18071, 3), (18077, 1), (18078, 1), (18079, 1), (18082, 2), (18085, 1), (18086, 1), (18087, 1), (18089, 2), (18093, 1), (18094, 1), (18095, 1), (18097, 2), (18098, 2), (18101, 1), (18102, 1), (18103, 1), (18109, 1), (18110, 1), (18111, 1), (18118, 1), (18119, 1), (18121, 2), (18127, 1), (18133, 1), (18134, 1), (18137, 2), (18138, 2), (18141, 1), (18142, 1), (18143, 1), (18145, 2), (18147, 2), (18149, 1), (18151, 1), (18154, 2), (18155, 2), (18157, 1), (18158, 3), (18159, 1), (18161, 2), (18163, 2), (18165, 1), (18166, 1), (18167, 1), (18169, 2), (18170, 2), (18173, 3), (18174, 1), (18181, 1), (18182, 1), (18183, 3), (18185, 2), (18190, 1), (18191, 1), (18193, 2), (18197, 1), (18199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero91F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos91F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck91F

#print axioms MonskyCheck91F.sel_zero91F
#print axioms MonskyCheck91F.sel_pos91F
