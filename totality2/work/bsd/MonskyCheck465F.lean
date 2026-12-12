/-
  bsd/MonskyCheck465F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 92801 ≤ n ≤ 93000, the lists of
  bsd/MonskyCheck465, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero465F   s₂(n) = 0 for every n in zeroList
    sel_pos465F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck465F
open MonskyCheck MonskyFast

def zeroList : List Nat := [92802, 92818, 92819, 92827, 92842, 92859, 92866, 92867, 92873, 92899, 92906, 92913, 92915, 92922, 92930, 92931, 92938, 92946, 92947, 92954, 92955, 92962, 92987, 92994, 92995]
def posList : List (Nat × Nat) := [(92801, 2), (92803, 2), (92805, 1), (92809, 2), (92810, 2), (92811, 2), (92813, 1), (92814, 1), (92815, 1), (92821, 1), (92822, 1), (92823, 1), (92829, 1), (92830, 1), (92831, 1), (92833, 2), (92834, 2), (92837, 3), (92838, 1), (92839, 1), (92841, 2), (92843, 2), (92845, 3), (92846, 1), (92847, 1), (92849, 2), (92851, 2), (92854, 1), (92857, 2), (92858, 2), (92861, 1), (92863, 1), (92865, 2), (92869, 1), (92870, 1), (92874, 4), (92877, 1), (92878, 1), (92879, 1), (92881, 2), (92882, 2), (92883, 2), (92885, 3), (92886, 1), (92887, 1), (92890, 2), (92891, 2), (92893, 1), (92894, 1), (92895, 1), (92897, 2), (92901, 1), (92902, 1), (92903, 1), (92905, 2), (92909, 3), (92910, 1), (92911, 1), (92914, 2), (92917, 1), (92918, 1), (92919, 1), (92921, 2), (92923, 2), (92926, 3), (92927, 1), (92929, 2), (92933, 1), (92935, 1), (92937, 2), (92939, 2), (92941, 1), (92942, 1), (92945, 2), (92949, 1), (92951, 1), (92957, 1), (92958, 1), (92959, 1), (92963, 2), (92965, 1), (92966, 1), (92967, 1), (92969, 2), (92971, 2), (92973, 1), (92974, 1), (92977, 2), (92978, 2), (92981, 3), (92982, 1), (92983, 1), (92985, 2), (92986, 2), (92989, 3), (92990, 1), (92991, 1), (92993, 2), (92998, 1), (92999, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero465F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos465F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck465F

#print axioms MonskyCheck465F.sel_zero465F
#print axioms MonskyCheck465F.sel_pos465F
