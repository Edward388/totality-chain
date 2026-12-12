/-
  bsd/MonskyCheck316F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 63001 ≤ n ≤ 63200, the lists of
  bsd/MonskyCheck316, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero316F   s₂(n) = 0 for every n in zeroList
    sel_pos316F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck316F
open MonskyCheck MonskyFast

def zeroList : List Nat := [63010, 63011, 63019, 63033, 63034, 63051, 63057, 63059, 63067, 63074, 63082, 63083, 63098, 63105, 63106, 63107, 63114, 63122, 63123, 63131, 63137, 63146, 63154, 63155, 63163, 63170, 63177, 63178, 63179, 63186, 63187, 63195]
def posList : List (Nat × Nat) := [(63003, 2), (63005, 3), (63006, 1), (63007, 1), (63013, 3), (63015, 3), (63017, 2), (63021, 1), (63022, 1), (63023, 1), (63026, 2), (63029, 1), (63030, 1), (63031, 1), (63035, 2), (63038, 1), (63039, 1), (63042, 2), (63043, 2), (63046, 1), (63047, 1), (63049, 2), (63053, 1), (63055, 1), (63058, 4), (63061, 1), (63062, 1), (63065, 2), (63066, 2), (63069, 1), (63070, 1), (63071, 1), (63073, 2), (63077, 1), (63078, 3), (63079, 1), (63085, 1), (63086, 1), (63087, 1), (63089, 2), (63091, 2), (63093, 1), (63094, 1), (63095, 1), (63097, 2), (63101, 1), (63102, 1), (63103, 1), (63109, 1), (63110, 1), (63111, 3), (63113, 2), (63115, 2), (63118, 1), (63119, 3), (63121, 2), (63127, 1), (63129, 2), (63130, 2), (63133, 1), (63134, 1), (63138, 2), (63139, 2), (63141, 1), (63142, 1), (63143, 3), (63145, 2), (63147, 2), (63149, 1), (63151, 1), (63157, 3), (63158, 1), (63159, 1), (63165, 1), (63166, 1), (63167, 1), (63169, 2), (63173, 1), (63174, 1), (63181, 1), (63182, 1), (63183, 1), (63185, 2), (63190, 3), (63191, 1), (63193, 2), (63194, 2), (63197, 1), (63199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero316F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos316F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck316F

#print axioms MonskyCheck316F.sel_zero316F
#print axioms MonskyCheck316F.sel_pos316F
