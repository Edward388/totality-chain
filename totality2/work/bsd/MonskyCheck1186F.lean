/-
  bsd/MonskyCheck1186F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 237001 ≤ n ≤ 237200, the lists of
  bsd/MonskyCheck1186, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1186F   s₂(n) = 0 for every n in zeroList
    sel_pos1186F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1186F
open MonskyCheck MonskyFast

def zeroList : List Nat := [237001, 237003, 237009, 237010, 237011, 237017, 237019, 237034, 237035, 237043, 237059, 237066, 237067, 237081, 237082, 237091, 237098, 237099, 237113, 237115, 237121, 237122, 237129, 237131, 237145, 237146, 237147, 237153, 237154, 237163, 237171, 237178, 237179, 237187, 237193, 237194]
def posList : List (Nat × Nat) := [(237002, 2), (237005, 1), (237007, 1), (237014, 3), (237018, 2), (237022, 1), (237023, 1), (237026, 2), (237027, 2), (237029, 1), (237030, 1), (237031, 1), (237037, 1), (237038, 3), (237041, 2), (237045, 1), (237046, 1), (237047, 1), (237049, 2), (237053, 1), (237054, 1), (237055, 1), (237057, 2), (237058, 2), (237061, 1), (237063, 1), (237065, 2), (237070, 1), (237071, 1), (237073, 2), (237074, 4), (237077, 1), (237079, 1), (237083, 2), (237085, 1), (237086, 1), (237089, 2), (237090, 4), (237093, 1), (237094, 1), (237095, 1), (237097, 2), (237101, 1), (237102, 1), (237103, 3), (237106, 2), (237109, 1), (237110, 1), (237117, 1), (237118, 3), (237119, 1), (237126, 1), (237127, 1), (237130, 2), (237133, 1), (237134, 1), (237135, 1), (237137, 2), (237138, 2), (237139, 2), (237142, 1), (237143, 1), (237149, 1), (237151, 1), (237155, 2), (237157, 1), (237161, 2), (237165, 1), (237166, 1), (237167, 1), (237170, 2), (237173, 1), (237174, 1), (237181, 3), (237182, 1), (237183, 1), (237185, 2), (237189, 1), (237190, 1), (237191, 1), (237197, 1), (237198, 1), (237199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero1186F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1186F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1186F

#print axioms MonskyCheck1186F.sel_zero1186F
#print axioms MonskyCheck1186F.sel_pos1186F
