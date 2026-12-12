/-
  bsd/MonskyCheck376F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 75001 ≤ n ≤ 75200, the lists of
  bsd/MonskyCheck376, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero376F   s₂(n) = 0 for every n in zeroList
    sel_pos376F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck376F
open MonskyCheck MonskyFast

def zeroList : List Nat := [75001, 75002, 75011, 75027, 75034, 75035, 75059, 75066, 75067, 75083, 75091, 75097, 75098, 75107, 75115, 75121, 75137, 75138, 75139, 75146, 75154, 75163, 75170, 75178, 75179, 75185, 75194]
def posList : List (Nat × Nat) := [(75003, 2), (75005, 1), (75007, 1), (75009, 2), (75010, 2), (75013, 1), (75014, 1), (75017, 2), (75018, 2), (75021, 1), (75022, 1), (75023, 3), (75026, 4), (75029, 1), (75030, 1), (75031, 1), (75037, 1), (75038, 1), (75039, 1), (75041, 2), (75043, 2), (75045, 1), (75046, 1), (75047, 3), (75049, 2), (75053, 1), (75054, 1), (75055, 1), (75057, 2), (75058, 2), (75061, 1), (75062, 1), (75063, 1), (75065, 2), (75070, 1), (75071, 1), (75073, 2), (75074, 2), (75077, 3), (75079, 1), (75081, 2), (75082, 2), (75085, 1), (75086, 1), (75089, 2), (75090, 2), (75093, 1), (75094, 1), (75095, 1), (75099, 2), (75101, 1), (75102, 1), (75103, 1), (75109, 1), (75110, 1), (75111, 1), (75113, 2), (75119, 1), (75122, 2), (75126, 1), (75127, 1), (75129, 2), (75130, 2), (75131, 2), (75133, 1), (75134, 1), (75135, 1), (75142, 1), (75143, 1), (75145, 2), (75147, 2), (75149, 1), (75151, 1), (75153, 2), (75155, 2), (75157, 3), (75158, 1), (75161, 2), (75162, 2), (75165, 1), (75167, 1), (75169, 2), (75171, 2), (75173, 1), (75174, 3), (75181, 1), (75182, 1), (75183, 1), (75187, 2), (75189, 1), (75190, 1), (75191, 1), (75193, 2), (75197, 1), (75198, 1), (75199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero376F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos376F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck376F

#print axioms MonskyCheck376F.sel_zero376F
#print axioms MonskyCheck376F.sel_pos376F
