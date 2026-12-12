/-
  bsd/MonskyCheck187F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 37201 ≤ n ≤ 37400, the lists of
  bsd/MonskyCheck187, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero187F   s₂(n) = 0 for every n in zeroList
    sel_pos187F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck187F
open MonskyCheck MonskyFast

def zeroList : List Nat := [37202, 37203, 37209, 37211, 37218, 37219, 37226, 37235, 37243, 37257, 37259, 37266, 37267, 37274, 37283, 37290, 37291, 37297, 37307, 37315, 37322, 37330, 37331, 37339, 37345, 37353, 37362, 37363, 37370, 37378, 37379]
def posList : List (Nat × Nat) := [(37201, 2), (37205, 1), (37207, 1), (37213, 1), (37214, 3), (37217, 2), (37221, 1), (37222, 1), (37223, 1), (37227, 2), (37229, 1), (37230, 1), (37231, 1), (37234, 2), (37237, 1), (37238, 1), (37239, 1), (37241, 2), (37245, 1), (37246, 1), (37247, 1), (37253, 1), (37254, 1), (37255, 1), (37258, 2), (37261, 1), (37262, 1), (37263, 1), (37265, 2), (37270, 1), (37271, 1), (37273, 2), (37277, 1), (37279, 1), (37282, 2), (37285, 1), (37286, 1), (37293, 1), (37294, 1), (37295, 1), (37298, 4), (37299, 2), (37301, 1), (37302, 3), (37306, 2), (37309, 1), (37310, 1), (37311, 1), (37313, 2), (37317, 1), (37318, 1), (37319, 1), (37321, 2), (37326, 1), (37327, 1), (37329, 2), (37333, 3), (37334, 3), (37335, 1), (37337, 2), (37342, 1), (37343, 1), (37346, 2), (37347, 2), (37351, 3), (37354, 2), (37355, 2), (37357, 1), (37358, 1), (37361, 2), (37365, 1), (37366, 1), (37367, 1), (37369, 2), (37371, 2), (37373, 1), (37374, 1), (37381, 3), (37382, 1), (37383, 1), (37385, 2), (37390, 1), (37391, 1), (37393, 2), (37394, 2), (37397, 1), (37398, 1), (37399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero187F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos187F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck187F

#print axioms MonskyCheck187F.sel_zero187F
#print axioms MonskyCheck187F.sel_pos187F
