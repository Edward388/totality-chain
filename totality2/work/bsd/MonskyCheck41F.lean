/-
  bsd/MonskyCheck41F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 8001 ≤ n ≤ 8200, the lists of
  bsd/MonskyCheck41, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero41F   s₂(n) = 0 for every n in zeroList
    sel_pos41F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck41F
open MonskyCheck MonskyFast

def zeroList : List Nat := [8003, 8011, 8018, 8026, 8034, 8035, 8041, 8042, 8049, 8051, 8058, 8059, 8066, 8074, 8097, 8099, 8113, 8121, 8123, 8129, 8130, 8147, 8155, 8171, 8178, 8179, 8186, 8187, 8193]
def posList : List (Nat × Nat) := [(8002, 2), (8005, 3), (8006, 1), (8007, 1), (8009, 2), (8013, 1), (8014, 1), (8015, 1), (8017, 2), (8021, 1), (8022, 1), (8023, 1), (8027, 2), (8029, 1), (8030, 1), (8031, 1), (8033, 2), (8038, 1), (8039, 1), (8043, 2), (8045, 3), (8047, 1), (8053, 1), (8054, 1), (8057, 2), (8061, 1), (8062, 1), (8063, 1), (8065, 2), (8067, 2), (8069, 1), (8070, 1), (8071, 1), (8077, 3), (8078, 1), (8079, 1), (8081, 2), (8083, 2), (8086, 1), (8087, 1), (8089, 2), (8090, 2), (8093, 1), (8094, 1), (8095, 1), (8098, 2), (8101, 1), (8102, 1), (8103, 3), (8105, 2), (8106, 2), (8110, 1), (8111, 1), (8114, 2), (8115, 2), (8117, 1), (8119, 3), (8122, 2), (8126, 3), (8131, 2), (8133, 1), (8135, 1), (8137, 2), (8138, 2), (8139, 2), (8141, 1), (8142, 1), (8143, 1), (8146, 2), (8149, 3), (8151, 1), (8153, 2), (8157, 1), (8158, 1), (8159, 1), (8161, 2), (8162, 2), (8165, 1), (8166, 1), (8167, 1), (8169, 2), (8170, 2), (8173, 1), (8174, 1), (8177, 2), (8182, 1), (8185, 2), (8189, 1), (8191, 1), (8194, 2), (8195, 2), (8197, 1), (8198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero41F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos41F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck41F

#print axioms MonskyCheck41F.sel_zero41F
#print axioms MonskyCheck41F.sel_pos41F
