/-
  bsd/MonskyCheck30F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 5801 ≤ n ≤ 6000, the lists of
  bsd/MonskyCheck30, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero30F   s₂(n) = 0 for every n in zeroList
    sel_pos30F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck30F
open MonskyCheck MonskyFast

def zeroList : List Nat := [5802, 5803, 5811, 5818, 5826, 5827, 5833, 5834, 5835, 5843, 5851, 5858, 5866, 5867, 5874, 5882, 5889, 5891, 5899, 5907, 5914, 5923, 5930, 5937, 5939, 5946, 5954, 5955, 5961, 5970, 5971, 5977, 5987]
def posList : List (Nat × Nat) := [(5801, 2), (5806, 1), (5807, 1), (5809, 2), (5810, 2), (5813, 1), (5815, 1), (5817, 2), (5821, 1), (5822, 1), (5829, 1), (5830, 1), (5837, 1), (5838, 1), (5839, 1), (5842, 2), (5845, 1), (5846, 1), (5847, 1), (5849, 2), (5853, 1), (5854, 1), (5855, 1), (5857, 2), (5861, 1), (5862, 1), (5863, 1), (5865, 2), (5869, 1), (5870, 1), (5871, 1), (5873, 2), (5878, 1), (5879, 1), (5881, 2), (5883, 2), (5885, 1), (5890, 2), (5893, 1), (5894, 1), (5897, 2), (5898, 2), (5901, 1), (5902, 1), (5903, 1), (5905, 2), (5906, 2), (5909, 1), (5910, 1), (5911, 3), (5917, 3), (5918, 1), (5919, 1), (5921, 2), (5926, 1), (5927, 1), (5933, 3), (5934, 1), (5935, 1), (5938, 2), (5941, 1), (5942, 1), (5943, 1), (5945, 2), (5947, 2), (5951, 1), (5953, 2), (5957, 1), (5959, 1), (5962, 2), (5963, 2), (5965, 1), (5966, 1), (5969, 2), (5973, 1), (5974, 1), (5979, 2), (5981, 1), (5982, 1), (5983, 3), (5986, 4), (5989, 3), (5990, 1), (5991, 1), (5993, 2), (5995, 2), (5997, 1), (5998, 1), (5999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero30F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos30F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck30F

#print axioms MonskyCheck30F.sel_zero30F
#print axioms MonskyCheck30F.sel_pos30F
