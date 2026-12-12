/-
  bsd/MonskyCheck215F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 42801 ≤ n ≤ 43000, the lists of
  bsd/MonskyCheck215, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero215F   s₂(n) = 0 for every n in zeroList
    sel_pos215F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck215F
open MonskyCheck MonskyFast

def zeroList : List Nat := [42801, 42803, 42810, 42811, 42819, 42827, 42859, 42873, 42874, 42883, 42899, 42907, 42914, 42915, 42922, 42923, 42945, 42946, 42947, 42954, 42963, 42969, 42970, 42971, 42977, 42978, 42979, 42986, 42987, 42994]
def posList : List (Nat × Nat) := [(42802, 2), (42805, 1), (42806, 3), (42807, 1), (42809, 2), (42814, 1), (42815, 1), (42817, 2), (42818, 2), (42821, 1), (42823, 1), (42829, 1), (42830, 1), (42833, 2), (42835, 2), (42837, 1), (42838, 1), (42839, 1), (42841, 2), (42842, 2), (42843, 2), (42845, 3), (42846, 1), (42847, 1), (42851, 2), (42853, 1), (42854, 1), (42855, 1), (42857, 2), (42861, 1), (42862, 1), (42863, 1), (42865, 2), (42866, 2), (42869, 1), (42870, 1), (42871, 1), (42877, 1), (42878, 1), (42879, 1), (42881, 4), (42882, 2), (42886, 3), (42887, 1), (42889, 2), (42890, 2), (42893, 1), (42895, 1), (42897, 2), (42898, 2), (42901, 1), (42902, 1), (42905, 2), (42906, 2), (42909, 1), (42910, 1), (42911, 1), (42913, 2), (42917, 1), (42918, 3), (42919, 1), (42927, 1), (42929, 2), (42931, 2), (42933, 1), (42934, 1), (42935, 1), (42937, 2), (42938, 2), (42941, 1), (42942, 1), (42943, 1), (42949, 1), (42951, 1), (42953, 2), (42958, 3), (42961, 2), (42962, 2), (42965, 1), (42967, 1), (42974, 1), (42981, 1), (42982, 1), (42983, 1), (42985, 2), (42989, 1), (42990, 1), (42991, 1), (42995, 2), (42997, 1), (42998, 1), (42999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero215F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos215F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck215F

#print axioms MonskyCheck215F.sel_zero215F
#print axioms MonskyCheck215F.sel_pos215F
