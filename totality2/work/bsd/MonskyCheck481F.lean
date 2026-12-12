/-
  bsd/MonskyCheck481F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 96001 ≤ n ≤ 96200, the lists of
  bsd/MonskyCheck481, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero481F   s₂(n) = 0 for every n in zeroList
    sel_pos481F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck481F
open MonskyCheck MonskyFast

def zeroList : List Nat := [96009, 96018, 96027, 96035, 96041, 96043, 96049, 96051, 96058, 96059, 96067, 96081, 96090, 96099, 96115, 96121, 96122, 96130, 96153, 96154, 96163, 96171, 96177, 96178, 96179, 96186, 96193]
def posList : List (Nat × Nat) := [(96001, 2), (96002, 2), (96005, 1), (96006, 1), (96007, 1), (96010, 2), (96011, 2), (96013, 1), (96014, 1), (96015, 1), (96017, 2), (96019, 2), (96022, 3), (96023, 1), (96029, 3), (96031, 1), (96033, 2), (96034, 2), (96037, 3), (96038, 1), (96042, 2), (96045, 1), (96046, 1), (96047, 3), (96053, 1), (96054, 1), (96055, 1), (96061, 1), (96062, 1), (96063, 1), (96065, 2), (96069, 3), (96070, 1), (96071, 1), (96073, 2), (96077, 3), (96078, 1), (96079, 1), (96082, 2), (96083, 2), (96085, 1), (96086, 1), (96087, 1), (96091, 2), (96094, 1), (96095, 1), (96097, 2), (96098, 2), (96101, 3), (96103, 3), (96105, 2), (96106, 2), (96107, 2), (96109, 3), (96110, 1), (96113, 2), (96114, 2), (96117, 1), (96118, 3), (96119, 1), (96126, 3), (96127, 1), (96131, 2), (96133, 1), (96134, 1), (96135, 1), (96137, 2), (96139, 2), (96141, 3), (96142, 1), (96143, 3), (96145, 2), (96146, 2), (96149, 1), (96151, 1), (96155, 2), (96157, 1), (96158, 1), (96159, 1), (96162, 2), (96166, 1), (96167, 1), (96169, 4), (96170, 2), (96173, 1), (96181, 1), (96182, 1), (96185, 2), (96189, 1), (96190, 1), (96191, 1), (96194, 2), (96197, 1), (96198, 3), (96199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero481F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos481F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck481F

#print axioms MonskyCheck481F.sel_zero481F
#print axioms MonskyCheck481F.sel_pos481F
