/-
  bsd/MonskyCheck245F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 48801 ≤ n ≤ 49000, the lists of
  bsd/MonskyCheck245, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero245F   s₂(n) = 0 for every n in zeroList
    sel_pos245F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck245F
open MonskyCheck MonskyFast

def zeroList : List Nat := [48801, 48802, 48803, 48810, 48826, 48835, 48842, 48851, 48858, 48859, 48866, 48874, 48882, 48883, 48891, 48907, 48914, 48921, 48922, 48938, 48939, 48945, 48947, 48954, 48961, 48963, 48970, 48986]
def posList : List (Nat × Nat) := [(48805, 1), (48806, 1), (48809, 2), (48811, 2), (48813, 1), (48814, 1), (48815, 3), (48817, 2), (48818, 2), (48819, 2), (48821, 1), (48822, 1), (48823, 1), (48827, 2), (48829, 1), (48830, 1), (48831, 1), (48833, 2), (48837, 3), (48838, 1), (48839, 1), (48845, 3), (48846, 1), (48847, 1), (48849, 2), (48854, 1), (48855, 1), (48857, 2), (48862, 1), (48863, 1), (48865, 2), (48867, 2), (48869, 1), (48871, 1), (48873, 2), (48877, 3), (48878, 1), (48881, 2), (48885, 1), (48886, 1), (48887, 1), (48889, 2), (48890, 2), (48893, 3), (48894, 1), (48895, 1), (48898, 2), (48899, 2), (48901, 1), (48903, 1), (48905, 2), (48909, 1), (48910, 1), (48911, 1), (48913, 4), (48917, 1), (48918, 1), (48919, 1), (48923, 2), (48926, 1), (48927, 1), (48929, 2), (48930, 2), (48931, 2), (48934, 3), (48935, 1), (48937, 2), (48941, 1), (48943, 1), (48946, 2), (48949, 1), (48953, 2), (48955, 2), (48957, 1), (48958, 1), (48959, 1), (48962, 2), (48965, 1), (48966, 3), (48967, 3), (48971, 2), (48973, 1), (48974, 3), (48977, 2), (48979, 2), (48981, 1), (48982, 3), (48983, 1), (48985, 2), (48989, 1), (48990, 1), (48991, 1), (48993, 2), (48994, 2), (48995, 2), (48997, 3), (48998, 1), (48999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero245F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos245F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck245F

#print axioms MonskyCheck245F.sel_zero245F
#print axioms MonskyCheck245F.sel_pos245F
