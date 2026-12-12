/-
  bsd/MonskyCheck37F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 7201 ≤ n ≤ 7400, the lists of
  bsd/MonskyCheck37, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero37F   s₂(n) = 0 for every n in zeroList
    sel_pos37F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck37F
open MonskyCheck MonskyFast

def zeroList : List Nat := [7201, 7202, 7211, 7219, 7226, 7233, 7235, 7242, 7243, 7249, 7251, 7257, 7258, 7259, 7274, 7282, 7283, 7305, 7306, 7307, 7314, 7315, 7322, 7323, 7329, 7330, 7331, 7339, 7354, 7363, 7377, 7385, 7386, 7387]
def posList : List (Nat × Nat) := [(7205, 1), (7206, 3), (7207, 1), (7210, 2), (7213, 1), (7214, 1), (7215, 1), (7217, 2), (7221, 1), (7222, 1), (7223, 3), (7229, 1), (7230, 3), (7231, 3), (7234, 2), (7237, 1), (7238, 1), (7239, 1), (7241, 2), (7246, 1), (7247, 1), (7253, 1), (7255, 1), (7261, 1), (7262, 1), (7265, 2), (7266, 2), (7269, 1), (7270, 1), (7271, 1), (7273, 2), (7277, 1), (7278, 1), (7279, 1), (7285, 1), (7286, 1), (7287, 1), (7289, 2), (7291, 2), (7293, 1), (7294, 1), (7295, 1), (7297, 2), (7298, 2), (7302, 1), (7303, 1), (7309, 1), (7310, 1), (7311, 1), (7313, 2), (7318, 1), (7319, 1), (7321, 2), (7327, 1), (7333, 1), (7334, 1), (7337, 2), (7338, 2), (7341, 1), (7342, 1), (7343, 1), (7345, 2), (7346, 2), (7347, 2), (7349, 1), (7351, 1), (7355, 2), (7357, 1), (7358, 1), (7359, 1), (7361, 4), (7365, 1), (7366, 1), (7367, 1), (7369, 2), (7370, 2), (7373, 1), (7374, 1), (7378, 2), (7379, 2), (7382, 1), (7383, 1), (7390, 1), (7391, 1), (7393, 2), (7394, 2), (7395, 2), (7397, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero37F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos37F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck37F

#print axioms MonskyCheck37F.sel_zero37F
#print axioms MonskyCheck37F.sel_pos37F
