/-
  bsd/MonskyCheck386F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 77001 ≤ n ≤ 77200, the lists of
  bsd/MonskyCheck386, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero386F   s₂(n) = 0 for every n in zeroList
    sel_pos386F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck386F
open MonskyCheck MonskyFast

def zeroList : List Nat := [77001, 77002, 77003, 77019, 77026, 77027, 77034, 77057, 77059, 77082, 77083, 77097, 77098, 77105, 77106, 77113, 77114, 77115, 77145, 77155, 77169, 77170, 77171, 77178, 77179, 77187, 77194]
def posList : List (Nat × Nat) := [(77005, 3), (77006, 1), (77007, 1), (77009, 2), (77010, 2), (77011, 2), (77014, 1), (77015, 1), (77017, 2), (77018, 2), (77021, 1), (77023, 1), (77029, 1), (77030, 1), (77033, 2), (77035, 2), (77037, 1), (77038, 1), (77039, 1), (77041, 2), (77042, 2), (77043, 2), (77045, 1), (77046, 3), (77047, 1), (77051, 2), (77053, 1), (77054, 1), (77055, 1), (77061, 1), (77062, 1), (77063, 1), (77065, 2), (77066, 2), (77069, 1), (77070, 1), (77071, 1), (77073, 2), (77074, 2), (77078, 1), (77079, 1), (77081, 2), (77086, 1), (77087, 1), (77089, 2), (77090, 2), (77091, 2), (77093, 1), (77095, 1), (77099, 2), (77101, 1), (77102, 1), (77107, 2), (77109, 1), (77110, 1), (77111, 1), (77117, 1), (77118, 1), (77119, 3), (77122, 2), (77123, 2), (77127, 1), (77129, 4), (77131, 2), (77133, 1), (77134, 1), (77135, 1), (77137, 2), (77138, 2), (77141, 1), (77142, 1), (77143, 1), (77146, 2), (77147, 2), (77149, 1), (77151, 1), (77153, 2), (77154, 2), (77158, 1), (77159, 1), (77161, 2), (77162, 2), (77165, 1), (77167, 1), (77173, 3), (77174, 1), (77177, 2), (77181, 1), (77182, 1), (77183, 1), (77185, 2), (77186, 2), (77189, 1), (77190, 1), (77191, 1), (77195, 2), (77197, 3), (77199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero386F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos386F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck386F

#print axioms MonskyCheck386F.sel_zero386F
#print axioms MonskyCheck386F.sel_pos386F
