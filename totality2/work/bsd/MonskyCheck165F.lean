/-
  bsd/MonskyCheck165F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 32801 ≤ n ≤ 33000, the lists of
  bsd/MonskyCheck165, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero165F   s₂(n) = 0 for every n in zeroList
    sel_pos165F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck165F
open MonskyCheck MonskyFast

def zeroList : List Nat := [32803, 32810, 32811, 32817, 32818, 32827, 32842, 32843, 32849, 32865, 32874, 32881, 32890, 32897, 32898, 32899, 32906, 32923, 32930, 32937, 32939, 32947, 32954, 32961, 32963, 32971, 32978, 32986, 32987]
def posList : List (Nat × Nat) := [(32801, 2), (32802, 2), (32806, 1), (32807, 1), (32809, 2), (32813, 1), (32815, 1), (32819, 2), (32821, 1), (32822, 1), (32826, 2), (32829, 1), (32831, 1), (32833, 2), (32834, 2), (32835, 2), (32837, 1), (32838, 1), (32839, 1), (32845, 3), (32846, 1), (32847, 1), (32853, 1), (32854, 1), (32855, 1), (32857, 2), (32858, 2), (32861, 1), (32862, 1), (32863, 1), (32866, 2), (32867, 2), (32869, 1), (32870, 1), (32871, 1), (32873, 2), (32878, 3), (32882, 4), (32883, 2), (32885, 1), (32887, 1), (32889, 2), (32891, 2), (32893, 3), (32894, 1), (32901, 1), (32902, 1), (32903, 1), (32905, 2), (32907, 2), (32909, 1), (32910, 1), (32911, 1), (32914, 2), (32915, 2), (32917, 1), (32918, 1), (32919, 1), (32921, 2), (32926, 1), (32927, 1), (32929, 4), (32933, 1), (32934, 1), (32935, 1), (32938, 2), (32941, 1), (32942, 1), (32943, 1), (32945, 2), (32951, 1), (32953, 2), (32957, 1), (32959, 1), (32962, 2), (32965, 1), (32966, 1), (32969, 2), (32970, 2), (32973, 1), (32974, 1), (32979, 2), (32981, 1), (32982, 3), (32983, 1), (32989, 1), (32990, 1), (32991, 1), (32993, 2), (32995, 2), (32997, 1), (32998, 1), (32999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero165F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos165F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck165F

#print axioms MonskyCheck165F.sel_zero165F
#print axioms MonskyCheck165F.sel_pos165F
