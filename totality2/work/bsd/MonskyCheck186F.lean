/-
  bsd/MonskyCheck186F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 37001 ≤ n ≤ 37200, the lists of
  bsd/MonskyCheck186, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero186F   s₂(n) = 0 for every n in zeroList
    sel_pos186F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck186F
open MonskyCheck MonskyFast

def zeroList : List Nat := [37001, 37002, 37003, 37010, 37019, 37034, 37041, 37043, 37059, 37066, 37073, 37074, 37081, 37082, 37090, 37091, 37113, 37114, 37123, 37129, 37130, 37131, 37137, 37139, 37145, 37146, 37154, 37155, 37162, 37163, 37171, 37178, 37194, 37195]
def posList : List (Nat × Nat) := [(37005, 1), (37006, 1), (37007, 1), (37009, 2), (37013, 1), (37014, 1), (37015, 1), (37018, 2), (37021, 1), (37022, 1), (37023, 1), (37027, 2), (37029, 1), (37031, 1), (37033, 2), (37037, 1), (37038, 1), (37039, 1), (37042, 2), (37045, 3), (37046, 1), (37047, 1), (37049, 2), (37051, 2), (37054, 3), (37055, 1), (37057, 2), (37058, 2), (37061, 1), (37063, 1), (37065, 2), (37067, 2), (37069, 1), (37070, 1), (37077, 1), (37078, 1), (37079, 1), (37083, 2), (37085, 1), (37086, 1), (37087, 1), (37094, 1), (37095, 1), (37097, 2), (37099, 2), (37101, 1), (37102, 1), (37103, 1), (37105, 2), (37106, 2), (37109, 1), (37110, 1), (37111, 1), (37115, 2), (37117, 1), (37118, 1), (37119, 1), (37121, 2), (37122, 2), (37126, 1), (37127, 1), (37133, 1), (37135, 1), (37138, 2), (37141, 3), (37149, 1), (37151, 1), (37153, 2), (37157, 3), (37158, 1), (37159, 1), (37165, 1), (37166, 1), (37167, 1), (37169, 2), (37173, 1), (37174, 1), (37177, 2), (37181, 1), (37182, 1), (37185, 2), (37186, 2), (37187, 2), (37189, 1), (37190, 1), (37193, 2), (37198, 3), (37199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero186F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos186F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck186F

#print axioms MonskyCheck186F.sel_zero186F
#print axioms MonskyCheck186F.sel_pos186F
