/-
  bsd/MonskyGap397F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 397 ≤ n ≤ 399, which no
  MonskyCheck block lists (bsd/MonskyCheck2 stops at 395, bsd/MonskyCheck3 starts at 401); evaluated by rfl with
  MonskyFast.s2F as in the MonskyCheck<k>F files (values from tools/mon_gap.py, which asks Lean's #eval).
    sel_zero397F   s₂(n) = 0 for every n in zeroList
    sel_pos397F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyGap397F
open MonskyFast

def zeroList : List Nat := []
def posList : List (Nat × Nat) := [(397, 1), (398, 1), (399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero397F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos397F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyGap397F

#print axioms MonskyGap397F.sel_zero397F
#print axioms MonskyGap397F.sel_pos397F
