/-
  bsd/MonskyCheck466F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 93001 ≤ n ≤ 93200, the lists of
  bsd/MonskyCheck466, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero466F   s₂(n) = 0 for every n in zeroList
    sel_pos466F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck466F
open MonskyCheck MonskyFast

def zeroList : List Nat := [93009, 93018, 93027, 93034, 93057, 93059, 93065, 93066, 93073, 93074, 93081, 93083, 93090, 93098, 93106, 93115, 93122, 93131, 93137, 93139, 93146, 93147, 93153, 93161, 93178, 93179, 93187]
def posList : List (Nat × Nat) := [(93001, 2), (93003, 2), (93005, 1), (93007, 1), (93010, 2), (93011, 2), (93013, 1), (93014, 1), (93017, 2), (93019, 2), (93021, 1), (93022, 1), (93023, 1), (93026, 4), (93029, 1), (93030, 1), (93031, 3), (93035, 2), (93037, 1), (93038, 1), (93039, 1), (93041, 4), (93043, 2), (93045, 1), (93046, 1), (93047, 1), (93053, 1), (93054, 1), (93055, 1), (93061, 1), (93062, 3), (93063, 1), (93067, 2), (93070, 1), (93071, 1), (93077, 1), (93079, 3), (93082, 2), (93085, 1), (93086, 1), (93089, 2), (93091, 2), (93093, 1), (93094, 3), (93095, 1), (93097, 2), (93099, 2), (93101, 3), (93102, 1), (93103, 1), (93107, 2), (93109, 1), (93110, 1), (93111, 1), (93113, 2), (93117, 1), (93118, 1), (93121, 2), (93126, 3), (93127, 3), (93129, 2), (93130, 2), (93133, 1), (93134, 1), (93135, 1), (93142, 1), (93143, 1), (93145, 2), (93151, 1), (93154, 2), (93155, 2), (93157, 1), (93158, 1), (93162, 2), (93163, 2), (93165, 1), (93166, 1), (93167, 1), (93169, 2), (93171, 2), (93173, 1), (93174, 1), (93181, 1), (93182, 1), (93183, 1), (93185, 2), (93189, 1), (93190, 1), (93191, 1), (93193, 4), (93194, 2), (93197, 1), (93199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero466F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos466F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck466F

#print axioms MonskyCheck466F.sel_zero466F
#print axioms MonskyCheck466F.sel_pos466F
