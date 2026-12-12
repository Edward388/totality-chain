/-
  bsd/MonskyCheck411F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 82001 ≤ n ≤ 82200, the lists of
  bsd/MonskyCheck411, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero411F   s₂(n) = 0 for every n in zeroList
    sel_pos411F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck411F
open MonskyCheck MonskyFast

def zeroList : List Nat := [82001, 82003, 82010, 82019, 82027, 82043, 82049, 82051, 82059, 82066, 82067, 82082, 82106, 82113, 82115, 82122, 82123, 82137, 82139, 82145, 82146, 82147, 82154, 82155, 82163, 82171, 82186, 82194, 82195]
def posList : List (Nat × Nat) := [(82002, 2), (82005, 1), (82006, 1), (82007, 1), (82009, 2), (82011, 2), (82013, 1), (82014, 1), (82015, 1), (82018, 2), (82021, 1), (82022, 1), (82023, 1), (82029, 1), (82030, 1), (82031, 1), (82033, 2), (82034, 2), (82037, 1), (82039, 1), (82041, 2), (82042, 4), (82045, 3), (82046, 1), (82047, 1), (82054, 1), (82055, 1), (82057, 2), (82058, 2), (82061, 3), (82063, 1), (82065, 2), (82069, 1), (82070, 1), (82073, 2), (82074, 2), (82077, 1), (82078, 1), (82079, 1), (82081, 2), (82083, 2), (82085, 1), (82086, 3), (82087, 1), (82090, 2), (82091, 2), (82093, 1), (82094, 1), (82095, 1), (82097, 2), (82099, 2), (82101, 1), (82102, 1), (82103, 3), (82105, 2), (82109, 1), (82110, 1), (82111, 1), (82114, 2), (82117, 1), (82118, 1), (82119, 1), (82121, 2), (82126, 1), (82127, 1), (82129, 2), (82130, 2), (82131, 2), (82133, 1), (82135, 1), (82138, 2), (82141, 1), (82142, 1), (82149, 1), (82151, 3), (82153, 2), (82157, 3), (82158, 1), (82162, 2), (82165, 1), (82166, 1), (82167, 1), (82169, 2), (82174, 1), (82177, 2), (82178, 2), (82181, 1), (82182, 1), (82183, 1), (82185, 2), (82187, 2), (82189, 1), (82190, 1), (82191, 1), (82193, 2), (82198, 1), (82199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero411F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos411F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck411F

#print axioms MonskyCheck411F.sel_zero411F
#print axioms MonskyCheck411F.sel_pos411F
