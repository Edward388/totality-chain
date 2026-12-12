/-
  bsd/MonskyCheck226F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 45001 ≤ n ≤ 45200, the lists of
  bsd/MonskyCheck226, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero226F   s₂(n) = 0 for every n in zeroList
    sel_pos226F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck226F
open MonskyCheck MonskyFast

def zeroList : List Nat := [45001, 45002, 45019, 45033, 45034, 45035, 45042, 45043, 45049, 45051, 45058, 45059, 45067, 45082, 45083, 45089, 45091, 45098, 45106, 45114, 45122, 45130, 45131, 45138, 45139, 45146, 45147, 45154, 45163, 45170, 45179, 45185, 45186, 45193, 45194]
def posList : List (Nat × Nat) := [(45003, 2), (45005, 3), (45006, 1), (45007, 1), (45010, 2), (45011, 2), (45013, 1), (45014, 1), (45015, 3), (45017, 2), (45021, 1), (45022, 1), (45023, 1), (45026, 2), (45029, 3), (45030, 1), (45037, 3), (45038, 3), (45039, 1), (45041, 2), (45046, 1), (45047, 1), (45053, 1), (45055, 1), (45057, 2), (45061, 1), (45062, 1), (45065, 2), (45066, 2), (45069, 1), (45070, 1), (45071, 1), (45073, 2), (45074, 2), (45077, 1), (45078, 1), (45079, 1), (45085, 1), (45086, 1), (45087, 3), (45093, 1), (45094, 1), (45095, 1), (45097, 2), (45101, 1), (45102, 1), (45103, 1), (45105, 2), (45107, 2), (45109, 1), (45110, 1), (45111, 1), (45113, 2), (45115, 2), (45118, 3), (45119, 1), (45121, 2), (45127, 1), (45134, 1), (45137, 2), (45141, 1), (45142, 1), (45143, 3), (45145, 2), (45149, 1), (45151, 1), (45155, 2), (45157, 1), (45158, 1), (45159, 1), (45161, 2), (45165, 1), (45166, 1), (45169, 2), (45173, 1), (45174, 1), (45181, 1), (45182, 1), (45183, 1), (45187, 2), (45190, 1), (45191, 1), (45195, 2), (45197, 1), (45199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero226F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos226F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck226F

#print axioms MonskyCheck226F.sel_zero226F
#print axioms MonskyCheck226F.sel_pos226F
