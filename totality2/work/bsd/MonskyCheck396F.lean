/-
  bsd/MonskyCheck396F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 79001 ≤ n ≤ 79200, the lists of
  bsd/MonskyCheck396, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero396F   s₂(n) = 0 for every n in zeroList
    sel_pos396F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck396F
open MonskyCheck MonskyFast

def zeroList : List Nat := [79003, 79010, 79017, 79018, 79026, 79027, 79034, 79041, 79043, 79057, 79067, 79073, 79082, 79090, 79097, 79098, 79106, 79107, 79113, 79115, 79122, 79123, 79130, 79139, 79147, 79154, 79161, 79162, 79170, 79178, 79179, 79187, 79194, 79195]
def posList : List (Nat × Nat) := [(79001, 2), (79005, 1), (79006, 1), (79009, 2), (79014, 1), (79015, 1), (79019, 2), (79021, 1), (79022, 1), (79023, 1), (79030, 3), (79031, 1), (79033, 4), (79035, 2), (79039, 1), (79042, 2), (79045, 3), (79046, 1), (79049, 2), (79051, 2), (79053, 1), (79055, 1), (79058, 2), (79061, 1), (79062, 3), (79063, 1), (79066, 2), (79069, 3), (79070, 1), (79071, 1), (79077, 1), (79078, 1), (79079, 1), (79081, 2), (79085, 1), (79087, 1), (79089, 2), (79091, 2), (79093, 1), (79094, 1), (79095, 1), (79099, 2), (79102, 1), (79103, 1), (79105, 2), (79109, 1), (79111, 1), (79114, 2), (79117, 3), (79118, 3), (79121, 2), (79126, 1), (79127, 1), (79129, 2), (79131, 2), (79133, 1), (79138, 2), (79141, 1), (79142, 1), (79143, 1), (79145, 2), (79149, 1), (79151, 1), (79153, 2), (79157, 1), (79158, 1), (79159, 1), (79163, 2), (79165, 1), (79166, 1), (79167, 1), (79169, 4), (79171, 2), (79174, 1), (79177, 2), (79181, 1), (79183, 1), (79185, 2), (79189, 1), (79190, 1), (79193, 2), (79197, 1), (79198, 3), (79199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero396F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos396F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck396F

#print axioms MonskyCheck396F.sel_zero396F
#print axioms MonskyCheck396F.sel_pos396F
