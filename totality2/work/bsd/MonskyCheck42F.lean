/-
  bsd/MonskyCheck42F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 8201 ≤ n ≤ 8400, the lists of
  bsd/MonskyCheck42, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero42F   s₂(n) = 0 for every n in zeroList
    sel_pos42F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck42F
open MonskyCheck MonskyFast

def zeroList : List Nat := [8201, 8203, 8210, 8211, 8218, 8219, 8227, 8242, 8243, 8259, 8265, 8266, 8267, 8274, 8282, 8283, 8290, 8291, 8314, 8315, 8323, 8331, 8337, 8338, 8339, 8346, 8355, 8362, 8363, 8371, 8378, 8387, 8394, 8395]
def posList : List (Nat × Nat) := [(8202, 2), (8205, 1), (8206, 1), (8207, 1), (8209, 2), (8213, 1), (8215, 1), (8221, 1), (8222, 1), (8223, 1), (8229, 1), (8230, 1), (8231, 1), (8233, 2), (8234, 2), (8237, 1), (8238, 1), (8239, 1), (8241, 2), (8245, 1), (8246, 1), (8247, 1), (8249, 2), (8251, 2), (8254, 1), (8255, 1), (8257, 2), (8258, 2), (8261, 1), (8263, 1), (8269, 1), (8270, 1), (8273, 2), (8277, 1), (8278, 1), (8279, 1), (8285, 1), (8286, 1), (8287, 1), (8293, 1), (8294, 1), (8295, 1), (8297, 2), (8299, 2), (8301, 1), (8302, 1), (8305, 2), (8306, 2), (8309, 1), (8310, 1), (8311, 1), (8313, 2), (8317, 1), (8318, 1), (8319, 1), (8321, 2), (8322, 2), (8326, 1), (8327, 1), (8329, 2), (8333, 3), (8335, 1), (8341, 1), (8342, 3), (8345, 2), (8347, 2), (8351, 1), (8353, 2), (8354, 2), (8357, 3), (8358, 1), (8359, 1), (8365, 1), (8366, 3), (8367, 1), (8369, 2), (8373, 1), (8374, 1), (8377, 2), (8382, 1), (8383, 1), (8385, 2), (8386, 2), (8389, 1), (8390, 1), (8391, 1), (8393, 2), (8398, 3), (8399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero42F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos42F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck42F

#print axioms MonskyCheck42F.sel_zero42F
#print axioms MonskyCheck42F.sel_pos42F
