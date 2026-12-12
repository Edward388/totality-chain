/-
  bsd/MonskyCheck156F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 31001 ≤ n ≤ 31200, the lists of
  bsd/MonskyCheck156, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero156F   s₂(n) = 0 for every n in zeroList
    sel_pos156F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck156F
open MonskyCheck MonskyFast

def zeroList : List Nat := [31002, 31003, 31009, 31010, 31011, 31019, 31026, 31027, 31034, 31035, 31042, 31051, 31058, 31074, 31082, 31089, 31090, 31091, 31099, 31123, 31130, 31137, 31139, 31147, 31154, 31155, 31161, 31162, 31163, 31170, 31171, 31178, 31179, 31187, 31195]
def posList : List (Nat × Nat) := [(31001, 2), (31006, 1), (31007, 1), (31013, 1), (31015, 1), (31018, 2), (31021, 1), (31022, 1), (31029, 1), (31030, 1), (31031, 1), (31033, 2), (31037, 1), (31038, 1), (31039, 1), (31043, 2), (31045, 1), (31047, 1), (31049, 2), (31053, 1), (31054, 1), (31055, 1), (31057, 2), (31061, 1), (31062, 1), (31063, 1), (31065, 2), (31067, 2), (31069, 1), (31070, 1), (31071, 1), (31073, 4), (31078, 3), (31079, 1), (31081, 2), (31083, 2), (31085, 1), (31087, 1), (31093, 1), (31094, 1), (31098, 4), (31101, 1), (31102, 1), (31103, 1), (31105, 2), (31106, 2), (31107, 2), (31109, 3), (31110, 1), (31111, 1), (31114, 2), (31118, 1), (31119, 1), (31121, 2), (31126, 1), (31127, 1), (31129, 2), (31133, 1), (31134, 1), (31135, 1), (31138, 2), (31141, 1), (31142, 1), (31143, 1), (31145, 2), (31146, 2), (31151, 1), (31153, 2), (31157, 1), (31159, 1), (31165, 1), (31166, 1), (31169, 2), (31173, 1), (31174, 1), (31177, 2), (31181, 1), (31182, 1), (31183, 1), (31186, 2), (31189, 1), (31190, 1), (31191, 1), (31193, 2), (31197, 1), (31198, 1), (31199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero156F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos156F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck156F

#print axioms MonskyCheck156F.sel_zero156F
#print axioms MonskyCheck156F.sel_pos156F
