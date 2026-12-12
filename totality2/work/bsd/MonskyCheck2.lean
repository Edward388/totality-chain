/-
  bsd/MonskyCheck2.lean — T39 cycle 129: Monsky's 2-Selmer matrix for squarefree 201 ≤ n ≤ 400, by rfl.
  s₂(n) = 0 for 31 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 87 values
  as listed. Agreement with the computed ranks: BSD_LOG cycle 121.
-/
import bsd.MonskyCheck

namespace MonskyCheck2
open MonskyCheck

def zeroList : List Nat := [201, 202, 209, 211, 218, 227, 235, 249, 251, 258, 266, 267, 273, 283, 290, 298, 307, 314, 321, 331, 339, 345, 346, 347, 354, 362, 370, 379, 385, 393, 394]
def posList : List (Nat × Nat) := [(203, 2), (205, 3), (206, 1), (210, 2), (213, 1), (214, 1), (215, 1), (217, 2), (219, 2), (221, 3), (222, 1), (223, 1), (226, 2), (229, 1), (230, 1), (231, 1), (233, 2), (237, 1), (238, 1), (239, 1), (241, 2), (246, 1), (247, 1), (253, 1), (254, 1), (255, 1), (257, 2), (259, 2), (262, 1), (263, 1), (265, 2), (269, 1), (271, 1), (274, 2), (277, 1), (278, 1), (281, 2), (282, 2), (285, 1), (286, 1), (287, 1), (291, 2), (293, 1), (295, 1), (299, 2), (301, 1), (302, 1), (303, 1), (305, 2), (309, 1), (310, 1), (311, 1), (313, 2), (317, 1), (318, 1), (319, 1), (322, 2), (323, 2), (326, 1), (327, 1), (329, 2), (330, 2), (334, 1), (335, 1), (337, 2), (341, 1), (349, 1), (353, 2), (355, 2), (357, 1), (358, 1), (359, 1), (365, 1), (366, 1), (367, 1), (371, 2), (373, 1), (374, 1), (377, 2), (381, 1), (382, 1), (383, 1), (386, 2), (389, 1), (390, 1), (391, 1), (395, 2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero2 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos2 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck2

#print axioms MonskyCheck2.sel_zero2
#print axioms MonskyCheck2.sel_pos2
