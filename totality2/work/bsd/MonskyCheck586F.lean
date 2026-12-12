/-
  bsd/MonskyCheck586F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 117001 ≤ n ≤ 117200, the lists of
  bsd/MonskyCheck586, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero586F   s₂(n) = 0 for every n in zeroList
    sel_pos586F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck586F
open MonskyCheck MonskyFast

def zeroList : List Nat := [117002, 117003, 117010, 117019, 117034, 117042, 117043, 117049, 117051, 117057, 117058, 117066, 117073, 117082, 117091, 117097, 117098, 117105, 117106, 117107, 117114, 117115, 117122, 117123, 117129, 117131, 117145, 117146, 117147, 117154, 117161, 117163, 117170, 117178, 117179, 117185, 117186, 117194]
def posList : List (Nat × Nat) := [(117001, 2), (117005, 1), (117006, 1), (117011, 2), (117013, 1), (117014, 3), (117015, 1), (117017, 2), (117021, 1), (117022, 1), (117023, 1), (117026, 2), (117029, 1), (117030, 1), (117031, 1), (117033, 2), (117035, 2), (117037, 1), (117038, 1), (117039, 1), (117041, 2), (117046, 1), (117047, 3), (117053, 1), (117055, 1), (117059, 2), (117062, 1), (117065, 2), (117067, 2), (117069, 1), (117070, 1), (117071, 1), (117074, 2), (117078, 1), (117079, 1), (117083, 2), (117085, 1), (117086, 1), (117087, 1), (117089, 2), (117093, 1), (117094, 1), (117095, 1), (117101, 1), (117102, 3), (117103, 1), (117109, 1), (117111, 1), (117118, 1), (117119, 1), (117121, 2), (117127, 1), (117130, 2), (117133, 1), (117134, 1), (117137, 2), (117138, 2), (117139, 2), (117141, 1), (117142, 1), (117143, 1), (117149, 1), (117151, 3), (117155, 2), (117157, 1), (117158, 1), (117165, 1), (117166, 3), (117167, 1), (117169, 2), (117173, 1), (117174, 1), (117177, 2), (117181, 1), (117182, 1), (117183, 1), (117187, 2), (117190, 1), (117191, 1), (117193, 2), (117195, 2), (117197, 1), (117199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero586F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos586F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck586F

#print axioms MonskyCheck586F.sel_zero586F
#print axioms MonskyCheck586F.sel_pos586F
