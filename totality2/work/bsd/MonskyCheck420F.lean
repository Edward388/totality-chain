/-
  bsd/MonskyCheck420F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 83801 ≤ n ≤ 84000, the lists of
  bsd/MonskyCheck420, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero420F   s₂(n) = 0 for every n in zeroList
    sel_pos420F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck420F
open MonskyCheck MonskyFast

def zeroList : List Nat := [83809, 83811, 83819, 83841, 83843, 83859, 83874, 83882, 83890, 83891, 83897, 83913, 83914, 83922, 83931, 83939, 83945, 83946, 83954, 83962, 83963, 83978, 83985, 83987, 83994, 83995]
def posList : List (Nat × Nat) := [(83801, 2), (83802, 2), (83803, 2), (83805, 1), (83806, 1), (83807, 1), (83813, 1), (83814, 1), (83815, 1), (83818, 2), (83821, 1), (83822, 1), (83823, 1), (83827, 2), (83829, 1), (83830, 1), (83831, 1), (83833, 2), (83834, 2), (83837, 3), (83838, 1), (83842, 2), (83845, 5), (83846, 3), (83847, 1), (83849, 2), (83851, 2), (83854, 1), (83855, 3), (83857, 2), (83858, 2), (83861, 1), (83863, 1), (83865, 2), (83866, 2), (83867, 2), (83869, 1), (83870, 1), (83873, 2), (83877, 3), (83878, 3), (83879, 1), (83881, 2), (83883, 2), (83885, 1), (83886, 3), (83887, 1), (83893, 1), (83894, 1), (83895, 1), (83899, 2), (83901, 1), (83902, 1), (83903, 1), (83905, 2), (83906, 2), (83909, 1), (83910, 1), (83911, 1), (83915, 2), (83917, 1), (83918, 1), (83919, 1), (83921, 2), (83923, 2), (83926, 1), (83927, 1), (83929, 2), (83930, 2), (83933, 1), (83935, 1), (83938, 2), (83941, 1), (83947, 2), (83949, 1), (83951, 1), (83953, 2), (83955, 2), (83957, 1), (83958, 1), (83959, 1), (83965, 1), (83966, 1), (83967, 1), (83969, 2), (83971, 2), (83973, 1), (83977, 2), (83981, 3), (83982, 1), (83983, 1), (83989, 1), (83990, 1), (83991, 1), (83998, 1), (83999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero420F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos420F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck420F

#print axioms MonskyCheck420F.sel_zero420F
#print axioms MonskyCheck420F.sel_pos420F
