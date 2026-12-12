/-
  bsd/MonskyCheck176F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 35001 ≤ n ≤ 35200, the lists of
  bsd/MonskyCheck176, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero176F   s₂(n) = 0 for every n in zeroList
    sel_pos176F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck176F
open MonskyCheck MonskyFast

def zeroList : List Nat := [35002, 35003, 35011, 35018, 35026, 35027, 35034, 35041, 35043, 35049, 35051, 35057, 35058, 35059, 35066, 35074, 35083, 35097, 35099, 35105, 35106, 35107, 35114, 35130, 35146, 35162, 35169, 35170, 35171, 35178, 35179, 35193, 35194]
def posList : List (Nat × Nat) := [(35005, 3), (35006, 3), (35007, 1), (35009, 2), (35013, 1), (35014, 1), (35015, 1), (35021, 1), (35022, 1), (35023, 1), (35029, 1), (35030, 1), (35031, 1), (35033, 2), (35038, 1), (35039, 1), (35042, 2), (35045, 1), (35047, 1), (35053, 1), (35054, 1), (35061, 1), (35062, 1), (35063, 3), (35065, 2), (35067, 2), (35069, 1), (35070, 1), (35071, 1), (35077, 1), (35078, 1), (35079, 1), (35081, 2), (35085, 1), (35086, 1), (35087, 1), (35089, 2), (35093, 1), (35094, 1), (35095, 1), (35098, 2), (35101, 1), (35102, 1), (35103, 1), (35110, 1), (35111, 1), (35113, 2), (35115, 2), (35117, 1), (35119, 1), (35121, 2), (35122, 4), (35123, 2), (35126, 1), (35129, 2), (35134, 1), (35135, 1), (35137, 4), (35138, 2), (35139, 2), (35141, 1), (35142, 3), (35143, 3), (35147, 2), (35149, 1), (35151, 1), (35153, 2), (35155, 4), (35157, 1), (35158, 1), (35159, 1), (35161, 2), (35165, 1), (35166, 1), (35167, 1), (35173, 1), (35174, 1), (35177, 2), (35183, 1), (35185, 2), (35186, 2), (35187, 2), (35189, 1), (35191, 1), (35195, 2), (35197, 1), (35198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero176F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos176F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck176F

#print axioms MonskyCheck176F.sel_zero176F
#print axioms MonskyCheck176F.sel_pos176F
