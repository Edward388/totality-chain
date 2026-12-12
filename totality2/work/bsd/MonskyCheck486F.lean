/-
  bsd/MonskyCheck486F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 97001 ≤ n ≤ 97200, the lists of
  bsd/MonskyCheck486, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero486F   s₂(n) = 0 for every n in zeroList
    sel_pos486F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck486F
open MonskyCheck MonskyFast

def zeroList : List Nat := [97003, 97009, 97017, 97033, 97049, 97051, 97058, 97066, 97067, 97082, 97089, 97090, 97097, 97098, 97099, 97107, 97113, 97115, 97122, 97123, 97139, 97147, 97162, 97170, 97171, 97178, 97179, 97187, 97193, 97195]
def posList : List (Nat × Nat) := [(97001, 2), (97005, 1), (97007, 1), (97010, 2), (97013, 1), (97014, 1), (97015, 1), (97018, 2), (97019, 2), (97021, 1), (97022, 1), (97023, 1), (97026, 2), (97027, 2), (97030, 1), (97031, 1), (97034, 2), (97035, 2), (97037, 1), (97039, 1), (97041, 2), (97043, 2), (97045, 1), (97046, 1), (97053, 1), (97054, 1), (97055, 1), (97057, 2), (97059, 2), (97062, 1), (97063, 1), (97070, 1), (97071, 1), (97073, 2), (97077, 1), (97078, 1), (97079, 1), (97081, 2), (97085, 1), (97086, 1), (97087, 3), (97091, 2), (97093, 1), (97094, 3), (97095, 1), (97102, 1), (97103, 1), (97105, 2), (97106, 2), (97111, 1), (97114, 2), (97117, 1), (97121, 2), (97126, 1), (97127, 1), (97129, 4), (97130, 2), (97131, 2), (97133, 1), (97134, 1), (97135, 1), (97138, 4), (97141, 1), (97142, 1), (97143, 1), (97145, 2), (97149, 1), (97151, 1), (97153, 2), (97154, 2), (97157, 1), (97158, 1), (97159, 1), (97161, 2), (97165, 1), (97166, 1), (97169, 2), (97174, 1), (97177, 2), (97181, 1), (97183, 1), (97185, 2), (97186, 2), (97189, 1), (97190, 1), (97194, 4), (97197, 1), (97198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero486F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos486F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck486F

#print axioms MonskyCheck486F.sel_zero486F
#print axioms MonskyCheck486F.sel_pos486F
