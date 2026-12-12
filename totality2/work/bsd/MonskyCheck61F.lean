/-
  bsd/MonskyCheck61F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 12001 ≤ n ≤ 12200, the lists of
  bsd/MonskyCheck61, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero61F   s₂(n) = 0 for every n in zeroList
    sel_pos61F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck61F
open MonskyCheck MonskyFast

def zeroList : List Nat := [12001, 12003, 12009, 12011, 12018, 12019, 12026, 12027, 12034, 12043, 12057, 12058, 12059, 12065, 12066, 12067, 12074, 12081, 12089, 12090, 12091, 12106, 12107, 12115, 12122, 12130, 12145, 12147, 12153, 12162, 12163, 12169, 12170, 12179, 12187, 12194]
def posList : List (Nat × Nat) := [(12002, 4), (12007, 1), (12010, 2), (12013, 1), (12014, 1), (12017, 2), (12021, 1), (12022, 1), (12023, 1), (12029, 1), (12030, 1), (12031, 1), (12035, 2), (12037, 1), (12038, 1), (12039, 1), (12041, 2), (12045, 1), (12046, 1), (12047, 1), (12049, 2), (12053, 1), (12055, 1), (12061, 1), (12062, 1), (12063, 1), (12070, 1), (12071, 1), (12073, 2), (12077, 1), (12079, 1), (12082, 2), (12083, 2), (12085, 1), (12086, 1), (12093, 1), (12094, 1), (12095, 3), (12097, 2), (12098, 2), (12099, 2), (12101, 1), (12102, 3), (12109, 1), (12110, 1), (12111, 1), (12113, 2), (12117, 1), (12118, 1), (12119, 1), (12121, 2), (12126, 1), (12127, 1), (12129, 2), (12131, 2), (12133, 1), (12134, 1), (12135, 1), (12137, 2), (12139, 2), (12142, 1), (12143, 1), (12146, 2), (12149, 1), (12151, 1), (12154, 2), (12155, 2), (12157, 1), (12158, 1), (12161, 2), (12165, 1), (12166, 3), (12171, 2), (12173, 3), (12174, 1), (12178, 2), (12181, 3), (12182, 1), (12183, 1), (12185, 2), (12189, 1), (12190, 1), (12191, 1), (12193, 2), (12197, 1), (12198, 1), (12199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero61F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos61F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck61F

#print axioms MonskyCheck61F.sel_zero61F
#print axioms MonskyCheck61F.sel_pos61F
