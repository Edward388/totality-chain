/-
  bsd/MonskyCheck36F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 7001 ≤ n ≤ 7200, the lists of
  bsd/MonskyCheck36, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero36F   s₂(n) = 0 for every n in zeroList
    sel_pos36F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck36F
open MonskyCheck MonskyFast

def zeroList : List Nat := [7009, 7010, 7017, 7019, 7026, 7027, 7034, 7035, 7041, 7043, 7066, 7067, 7073, 7082, 7090, 7091, 7099, 7106, 7107, 7113, 7114, 7115, 7122, 7123, 7130, 7138, 7147, 7161, 7162, 7163, 7169, 7178, 7179, 7187, 7194]
def posList : List (Nat × Nat) := [(7001, 2), (7003, 2), (7005, 1), (7006, 3), (7013, 1), (7014, 1), (7015, 1), (7021, 1), (7022, 1), (7023, 1), (7030, 1), (7031, 3), (7033, 2), (7037, 1), (7039, 1), (7042, 2), (7045, 3), (7046, 1), (7049, 2), (7051, 2), (7053, 1), (7054, 1), (7055, 1), (7057, 2), (7058, 2), (7059, 2), (7061, 1), (7062, 1), (7063, 3), (7069, 1), (7070, 1), (7071, 1), (7077, 3), (7078, 1), (7079, 1), (7081, 4), (7085, 1), (7086, 1), (7087, 1), (7089, 2), (7093, 3), (7094, 1), (7095, 1), (7097, 2), (7102, 1), (7103, 1), (7109, 1), (7111, 1), (7117, 1), (7118, 1), (7121, 2), (7126, 1), (7127, 1), (7129, 2), (7131, 2), (7133, 1), (7134, 1), (7135, 1), (7141, 1), (7142, 1), (7143, 1), (7145, 2), (7149, 1), (7151, 1), (7153, 2), (7157, 3), (7158, 1), (7159, 1), (7165, 1), (7166, 1), (7167, 1), (7170, 2), (7171, 2), (7174, 1), (7177, 2), (7181, 1), (7183, 1), (7185, 2), (7186, 2), (7189, 1), (7190, 1), (7193, 2), (7195, 2), (7197, 1), (7198, 1), (7199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero36F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos36F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck36F

#print axioms MonskyCheck36F.sel_zero36F
#print axioms MonskyCheck36F.sel_pos36F
