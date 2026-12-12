/-
  bsd/MonskyCheck606F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 121001 ≤ n ≤ 121200, the lists of
  bsd/MonskyCheck606, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero606F   s₂(n) = 0 for every n in zeroList
    sel_pos606F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck606F
open MonskyCheck MonskyFast

def zeroList : List Nat := [121002, 121003, 121009, 121010, 121011, 121018, 121019, 121027, 121033, 121034, 121035, 121051, 121065, 121066, 121067, 121083, 121090, 121097, 121099, 121106, 121114, 121115, 121123, 121130, 121137, 121138, 121139, 121147, 121154, 121155, 121161, 121163, 121170, 121171, 121178, 121186]
def posList : List (Nat × Nat) := [(121001, 2), (121006, 1), (121007, 1), (121013, 1), (121015, 1), (121017, 2), (121021, 1), (121022, 1), (121026, 2), (121029, 1), (121031, 3), (121037, 1), (121038, 1), (121039, 1), (121042, 2), (121043, 2), (121045, 1), (121046, 1), (121047, 1), (121049, 2), (121053, 1), (121054, 1), (121055, 3), (121057, 4), (121058, 2), (121061, 1), (121062, 1), (121063, 1), (121069, 1), (121070, 1), (121071, 1), (121073, 4), (121074, 2), (121078, 1), (121081, 2), (121082, 2), (121085, 1), (121087, 1), (121089, 2), (121093, 1), (121094, 1), (121098, 2), (121101, 1), (121102, 3), (121103, 1), (121105, 2), (121107, 2), (121109, 1), (121110, 1), (121111, 1), (121117, 1), (121118, 1), (121119, 1), (121126, 1), (121127, 1), (121129, 2), (121133, 3), (121134, 1), (121135, 1), (121142, 1), (121143, 1), (121145, 2), (121146, 2), (121151, 1), (121153, 4), (121157, 1), (121159, 3), (121162, 2), (121165, 1), (121166, 1), (121169, 2), (121174, 1), (121179, 2), (121181, 1), (121182, 1), (121183, 1), (121187, 2), (121189, 1), (121190, 1), (121191, 3), (121193, 2), (121195, 2), (121197, 1), (121198, 1), (121199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero606F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos606F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck606F

#print axioms MonskyCheck606F.sel_zero606F
#print axioms MonskyCheck606F.sel_pos606F
