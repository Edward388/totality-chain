/-
  bsd/MonskyCheck421F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 84001 ≤ n ≤ 84200, the lists of
  bsd/MonskyCheck421, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero421F   s₂(n) = 0 for every n in zeroList
    sel_pos421F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck421F
open MonskyCheck MonskyFast

def zeroList : List Nat := [84003, 84011, 84018, 84019, 84026, 84057, 84058, 84059, 84065, 84066, 84067, 84073, 84074, 84081, 84090, 84091, 84107, 84115, 84122, 84129, 84131, 84138, 84153, 84154, 84163, 84179, 84187, 84193, 84194]
def posList : List (Nat × Nat) := [(84001, 2), (84002, 2), (84005, 1), (84007, 1), (84009, 2), (84010, 2), (84013, 1), (84014, 1), (84017, 2), (84021, 1), (84022, 3), (84023, 1), (84027, 2), (84029, 1), (84030, 1), (84031, 3), (84034, 2), (84037, 1), (84038, 1), (84039, 1), (84041, 2), (84043, 2), (84045, 1), (84046, 1), (84047, 1), (84049, 2), (84053, 1), (84054, 1), (84055, 1), (84061, 1), (84062, 1), (84063, 1), (84070, 3), (84071, 1), (84077, 1), (84079, 1), (84082, 4), (84083, 2), (84085, 1), (84086, 1), (84089, 2), (84093, 1), (84094, 1), (84097, 2), (84098, 2), (84101, 3), (84102, 1), (84103, 3), (84106, 2), (84109, 3), (84110, 1), (84117, 1), (84118, 1), (84119, 1), (84121, 2), (84126, 1), (84127, 1), (84130, 2), (84134, 3), (84135, 3), (84137, 2), (84139, 2), (84142, 1), (84143, 1), (84145, 2), (84146, 2), (84147, 2), (84149, 3), (84151, 1), (84155, 2), (84157, 1), (84158, 1), (84161, 2), (84165, 1), (84166, 1), (84167, 3), (84169, 2), (84170, 2), (84171, 2), (84173, 1), (84174, 1), (84178, 2), (84181, 1), (84183, 1), (84185, 2), (84189, 1), (84190, 1), (84191, 1), (84197, 3), (84198, 1), (84199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero421F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos421F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck421F

#print axioms MonskyCheck421F.sel_zero421F
#print axioms MonskyCheck421F.sel_pos421F
