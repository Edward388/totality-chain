/-
  bsd/MonskyCheck32F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 6201 ≤ n ≤ 6400, the lists of
  bsd/MonskyCheck32, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero32F   s₂(n) = 0 for every n in zeroList
    sel_pos32F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck32F
open MonskyCheck MonskyFast

def zeroList : List Nat := [6203, 6211, 6218, 6226, 6227, 6234, 6235, 6243, 6249, 6258, 6259, 6265, 6266, 6281, 6289, 6297, 6298, 6299, 6306, 6313, 6314, 6322, 6323, 6330, 6331, 6362, 6369, 6378, 6379, 6387, 6393]
def posList : List (Nat × Nat) := [(6202, 2), (6205, 1), (6206, 1), (6207, 1), (6209, 2), (6213, 1), (6214, 1), (6215, 1), (6217, 2), (6221, 1), (6222, 1), (6229, 1), (6230, 1), (6231, 1), (6233, 2), (6238, 1), (6239, 1), (6242, 2), (6245, 3), (6247, 1), (6251, 2), (6254, 1), (6257, 2), (6261, 1), (6262, 1), (6263, 1), (6267, 2), (6269, 1), (6270, 1), (6271, 1), (6274, 2), (6277, 1), (6278, 1), (6279, 1), (6283, 2), (6285, 1), (6286, 3), (6287, 1), (6290, 2), (6293, 1), (6294, 1), (6295, 1), (6301, 1), (6302, 1), (6303, 1), (6305, 2), (6307, 2), (6310, 1), (6311, 1), (6315, 2), (6317, 1), (6319, 3), (6326, 1), (6329, 2), (6333, 1), (6334, 1), (6335, 1), (6337, 2), (6338, 2), (6339, 2), (6341, 3), (6342, 1), (6343, 1), (6346, 2), (6347, 2), (6349, 1), (6351, 1), (6353, 2), (6355, 4), (6357, 1), (6359, 1), (6361, 2), (6365, 1), (6366, 1), (6367, 1), (6371, 2), (6373, 1), (6374, 1), (6377, 2), (6382, 1), (6383, 1), (6385, 2), (6386, 2), (6389, 1), (6391, 1), (6394, 2), (6395, 2), (6397, 1), (6398, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero32F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos32F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck32F

#print axioms MonskyCheck32F.sel_zero32F
#print axioms MonskyCheck32F.sel_pos32F
