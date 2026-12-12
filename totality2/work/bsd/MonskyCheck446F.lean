/-
  bsd/MonskyCheck446F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 89001 ≤ n ≤ 89200, the lists of
  bsd/MonskyCheck446, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero446F   s₂(n) = 0 for every n in zeroList
    sel_pos446F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck446F
open MonskyCheck MonskyFast

def zeroList : List Nat := [89002, 89003, 89011, 89027, 89035, 89043, 89049, 89051, 89058, 89065, 89066, 89067, 89083, 89089, 89097, 89098, 89099, 89106, 89107, 89114, 89115, 89122, 89123, 89129, 89130, 89139, 89161, 89169, 89170, 89179, 89186]
def posList : List (Nat × Nat) := [(89005, 1), (89006, 1), (89007, 1), (89009, 2), (89013, 1), (89014, 1), (89015, 1), (89017, 2), (89018, 2), (89021, 1), (89022, 1), (89023, 1), (89026, 2), (89029, 3), (89030, 1), (89031, 1), (89034, 2), (89038, 1), (89039, 1), (89041, 2), (89045, 1), (89047, 3), (89053, 1), (89054, 1), (89057, 2), (89059, 2), (89061, 1), (89062, 1), (89069, 1), (89070, 1), (89071, 1), (89074, 2), (89077, 3), (89078, 3), (89079, 1), (89081, 2), (89085, 1), (89086, 1), (89087, 1), (89090, 2), (89094, 1), (89095, 1), (89101, 1), (89102, 1), (89103, 1), (89105, 2), (89110, 1), (89111, 1), (89113, 2), (89117, 3), (89119, 1), (89121, 2), (89126, 1), (89133, 1), (89134, 3), (89135, 1), (89137, 2), (89138, 2), (89141, 1), (89142, 1), (89143, 1), (89147, 2), (89149, 1), (89151, 1), (89153, 2), (89155, 2), (89157, 1), (89158, 1), (89159, 3), (89162, 2), (89165, 1), (89166, 1), (89171, 2), (89173, 1), (89174, 1), (89178, 2), (89182, 1), (89183, 1), (89185, 2), (89187, 2), (89189, 1), (89191, 3), (89193, 2), (89194, 2), (89195, 2), (89197, 1), (89198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero446F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos446F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck446F

#print axioms MonskyCheck446F.sel_zero446F
#print axioms MonskyCheck446F.sel_pos446F
