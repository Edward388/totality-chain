/-
  bsd/MonskyCheck106F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 21001 ≤ n ≤ 21200, the lists of
  bsd/MonskyCheck106, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero106F   s₂(n) = 0 for every n in zeroList
    sel_pos106F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck106F
open MonskyCheck MonskyFast

def zeroList : List Nat := [21002, 21003, 21010, 21011, 21018, 21019, 21027, 21035, 21043, 21057, 21059, 21065, 21066, 21067, 21081, 21082, 21083, 21091, 21106, 21107, 21113, 21122, 21129, 21130, 21131, 21139, 21153, 21163, 21178, 21179, 21185, 21187, 21194]
def posList : List (Nat × Nat) := [(21001, 2), (21005, 3), (21007, 1), (21009, 2), (21013, 1), (21014, 1), (21017, 2), (21022, 1), (21023, 1), (21026, 2), (21029, 3), (21030, 1), (21031, 1), (21034, 2), (21037, 3), (21038, 1), (21039, 1), (21041, 2), (21045, 1), (21046, 1), (21047, 1), (21049, 2), (21053, 1), (21055, 1), (21058, 2), (21061, 1), (21062, 1), (21063, 1), (21071, 1), (21073, 2), (21074, 2), (21077, 1), (21079, 1), (21085, 1), (21086, 1), (21089, 2), (21090, 2), (21093, 1), (21094, 1), (21095, 1), (21098, 4), (21099, 2), (21101, 1), (21102, 1), (21103, 1), (21109, 1), (21110, 1), (21111, 1), (21115, 2), (21117, 1), (21118, 1), (21121, 2), (21126, 1), (21127, 1), (21133, 1), (21134, 1), (21135, 1), (21137, 2), (21138, 2), (21143, 1), (21145, 2), (21146, 2), (21147, 2), (21149, 1), (21151, 1), (21154, 2), (21155, 2), (21157, 1), (21158, 1), (21161, 2), (21162, 2), (21165, 1), (21166, 1), (21167, 1), (21169, 2), (21170, 2), (21171, 2), (21173, 1), (21174, 3), (21181, 1), (21182, 1), (21183, 1), (21189, 3), (21190, 1), (21191, 1), (21193, 2), (21197, 1), (21198, 1), (21199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero106F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos106F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck106F

#print axioms MonskyCheck106F.sel_zero106F
#print axioms MonskyCheck106F.sel_pos106F
