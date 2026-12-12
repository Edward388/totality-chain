/-
  bsd/MonskyCheck696F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 139001 ≤ n ≤ 139200, the lists of
  bsd/MonskyCheck696, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero696F   s₂(n) = 0 for every n in zeroList
    sel_pos696F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck696F
open MonskyCheck MonskyFast

def zeroList : List Nat := [139002, 139010, 139011, 139017, 139019, 139034, 139035, 139042, 139049, 139051, 139065, 139066, 139067, 139083, 139089, 139091, 139105, 139106, 139107, 139114, 139115, 139123, 139130, 139137, 139139, 139147, 139155, 139161, 139163, 139170, 139171, 139178, 139179, 139187]
def posList : List (Nat × Nat) := [(139001, 4), (139003, 2), (139006, 1), (139007, 1), (139015, 1), (139018, 2), (139021, 1), (139022, 1), (139026, 2), (139027, 2), (139030, 1), (139031, 1), (139033, 2), (139037, 1), (139038, 1), (139039, 1), (139043, 2), (139045, 3), (139046, 1), (139047, 1), (139053, 1), (139054, 1), (139055, 1), (139057, 2), (139058, 2), (139061, 1), (139063, 1), (139069, 1), (139070, 1), (139071, 1), (139073, 2), (139074, 2), (139078, 1), (139079, 1), (139081, 2), (139082, 2), (139085, 1), (139090, 2), (139093, 1), (139094, 1), (139097, 2), (139098, 2), (139099, 2), (139101, 1), (139102, 1), (139103, 1), (139109, 1), (139110, 1), (139117, 1), (139118, 1), (139119, 1), (139121, 2), (139126, 1), (139133, 1), (139134, 1), (139135, 1), (139138, 4), (139141, 1), (139142, 1), (139143, 1), (139145, 2), (139146, 2), (139151, 1), (139153, 2), (139154, 4), (139157, 1), (139162, 2), (139165, 3), (139166, 1), (139169, 2), (139173, 3), (139174, 1), (139177, 2), (139181, 1), (139182, 1), (139183, 1), (139186, 2), (139189, 3), (139190, 1), (139191, 1), (139193, 2), (139195, 2), (139197, 1), (139198, 1), (139199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero696F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos696F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck696F

#print axioms MonskyCheck696F.sel_zero696F
#print axioms MonskyCheck696F.sel_pos696F
