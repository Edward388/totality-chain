/-
  bsd/MonskyCheck1175F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 234801 ≤ n ≤ 235000, the lists of
  bsd/MonskyCheck1175, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1175F   s₂(n) = 0 for every n in zeroList
    sel_pos1175F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1175F
open MonskyCheck MonskyFast

def zeroList : List Nat := [234802, 234803, 234811, 234817, 234826, 234827, 234834, 234835, 234842, 234849, 234851, 234858, 234866, 234874, 234890, 234907, 234921, 234930, 234931, 234938, 234947, 234969, 234970, 234971, 234978, 234979, 234986, 234987, 234993, 234995]
def posList : List (Nat × Nat) := [(234805, 3), (234806, 1), (234807, 1), (234809, 2), (234813, 1), (234814, 3), (234815, 1), (234818, 2), (234821, 3), (234822, 1), (234829, 1), (234830, 1), (234831, 1), (234833, 2), (234838, 1), (234839, 1), (234841, 2), (234843, 2), (234845, 1), (234847, 1), (234853, 1), (234854, 1), (234859, 2), (234862, 1), (234863, 1), (234865, 2), (234867, 2), (234869, 1), (234870, 1), (234871, 1), (234877, 3), (234878, 1), (234879, 1), (234881, 4), (234883, 2), (234885, 1), (234886, 1), (234887, 1), (234889, 2), (234893, 1), (234894, 1), (234895, 3), (234897, 2), (234898, 4), (234899, 2), (234901, 1), (234902, 1), (234903, 1), (234905, 2), (234911, 1), (234913, 2), (234914, 4), (234915, 2), (234917, 1), (234919, 1), (234922, 2), (234923, 4), (234926, 1), (234929, 2), (234933, 1), (234934, 1), (234935, 1), (234937, 2), (234939, 2), (234941, 1), (234942, 1), (234943, 3), (234946, 2), (234949, 1), (234951, 1), (234953, 2), (234958, 1), (234959, 1), (234961, 2), (234962, 2), (234965, 1), (234966, 1), (234967, 1), (234973, 1), (234974, 3), (234977, 2), (234983, 3), (234985, 2), (234989, 1), (234991, 1), (234994, 2), (234997, 1), (234998, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1175F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1175F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1175F

#print axioms MonskyCheck1175F.sel_zero1175F
#print axioms MonskyCheck1175F.sel_pos1175F
