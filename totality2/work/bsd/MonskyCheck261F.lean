/-
  bsd/MonskyCheck261F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 52001 ≤ n ≤ 52200, the lists of
  bsd/MonskyCheck261, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero261F   s₂(n) = 0 for every n in zeroList
    sel_pos261F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck261F
open MonskyCheck MonskyFast

def zeroList : List Nat := [52017, 52019, 52027, 52041, 52042, 52043, 52051, 52058, 52067, 52073, 52089, 52097, 52106, 52113, 52115, 52129, 52130, 52139, 52147, 52154, 52161, 52162, 52163, 52179, 52187, 52194]
def posList : List (Nat × Nat) := [(52001, 2), (52003, 2), (52005, 1), (52006, 1), (52007, 1), (52009, 2), (52010, 2), (52013, 3), (52014, 1), (52015, 1), (52018, 2), (52021, 1), (52023, 1), (52026, 2), (52031, 1), (52033, 2), (52034, 2), (52035, 2), (52037, 3), (52039, 1), (52045, 1), (52046, 1), (52049, 2), (52053, 1), (52054, 3), (52055, 1), (52057, 2), (52059, 2), (52061, 1), (52062, 1), (52063, 1), (52066, 2), (52069, 1), (52070, 3), (52071, 1), (52077, 1), (52078, 1), (52079, 1), (52081, 2), (52082, 2), (52085, 1), (52086, 1), (52090, 2), (52091, 2), (52093, 3), (52095, 1), (52098, 2), (52099, 2), (52102, 1), (52103, 1), (52105, 2), (52107, 2), (52109, 1), (52114, 2), (52117, 1), (52118, 1), (52121, 2), (52122, 2), (52123, 2), (52126, 1), (52127, 1), (52131, 2), (52133, 3), (52134, 3), (52135, 1), (52138, 2), (52141, 1), (52143, 1), (52145, 2), (52149, 1), (52153, 2), (52157, 1), (52158, 1), (52159, 1), (52165, 1), (52166, 1), (52167, 1), (52169, 2), (52170, 2), (52171, 2), (52174, 1), (52177, 2), (52178, 2), (52181, 1), (52183, 1), (52186, 2), (52189, 1), (52190, 1), (52193, 2), (52195, 2), (52197, 1), (52198, 1), (52199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero261F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos261F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck261F

#print axioms MonskyCheck261F.sel_zero261F
#print axioms MonskyCheck261F.sel_pos261F
