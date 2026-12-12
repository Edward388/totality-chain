/-
  bsd/MonskyCheck1130F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 225801 ≤ n ≤ 226000, the lists of
  bsd/MonskyCheck1130, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1130F   s₂(n) = 0 for every n in zeroList
    sel_pos1130F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1130F
open MonskyCheck MonskyFast

def zeroList : List Nat := [225802, 225818, 225827, 225834, 225843, 225849, 225857, 225858, 225859, 225874, 225897, 225914, 225921, 225923, 225931, 225938, 225947, 225969, 225978, 225979, 225987, 225993, 225994]
def posList : List (Nat × Nat) := [(225803, 2), (225805, 3), (225807, 1), (225809, 2), (225811, 2), (225813, 3), (225814, 1), (225815, 1), (225817, 4), (225821, 1), (225822, 1), (225823, 1), (225826, 2), (225829, 1), (225830, 1), (225831, 1), (225833, 2), (225838, 1), (225839, 1), (225842, 2), (225845, 1), (225847, 1), (225851, 2), (225853, 1), (225854, 1), (225861, 1), (225862, 1), (225863, 1), (225865, 2), (225866, 2), (225867, 2), (225869, 1), (225870, 1), (225871, 1), (225877, 1), (225878, 1), (225879, 1), (225881, 2), (225886, 1), (225887, 1), (225889, 2), (225893, 3), (225894, 1), (225895, 1), (225898, 2), (225899, 2), (225901, 3), (225902, 1), (225903, 1), (225905, 2), (225906, 2), (225910, 1), (225911, 1), (225913, 2), (225915, 2), (225917, 1), (225919, 1), (225922, 2), (225926, 3), (225929, 2), (225930, 2), (225933, 1), (225934, 1), (225935, 1), (225937, 2), (225941, 1), (225942, 3), (225943, 1), (225946, 2), (225949, 1), (225951, 1), (225955, 2), (225957, 1), (225958, 1), (225959, 1), (225961, 2), (225962, 2), (225965, 1), (225966, 1), (225967, 1), (225970, 2), (225971, 2), (225973, 1), (225974, 1), (225977, 2), (225982, 1), (225983, 1), (225985, 2), (225989, 1), (225991, 1), (225995, 2), (225997, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1130F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1130F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1130F

#print axioms MonskyCheck1130F.sel_zero1130F
#print axioms MonskyCheck1130F.sel_pos1130F
