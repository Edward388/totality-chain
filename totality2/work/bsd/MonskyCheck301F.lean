/-
  bsd/MonskyCheck301F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 60001 ≤ n ≤ 60200, the lists of
  bsd/MonskyCheck301, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero301F   s₂(n) = 0 for every n in zeroList
    sel_pos301F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck301F
open MonskyCheck MonskyFast

def zeroList : List Nat := [60002, 60010, 60011, 60018, 60026, 60027, 60033, 60034, 60035, 60043, 60049, 60058, 60059, 60067, 60081, 60082, 60083, 60090, 60091, 60097, 60099, 60105, 60107, 60121, 60122, 60131, 60139, 60145, 60153, 60154, 60155, 60162, 60163, 60170, 60186, 60195]
def posList : List (Nat × Nat) := [(60001, 2), (60005, 1), (60006, 3), (60007, 1), (60009, 2), (60013, 1), (60014, 1), (60015, 1), (60017, 2), (60019, 2), (60022, 1), (60023, 3), (60029, 1), (60031, 1), (60037, 1), (60038, 3), (60041, 2), (60042, 2), (60045, 1), (60046, 1), (60047, 1), (60051, 2), (60053, 1), (60054, 3), (60055, 1), (60061, 1), (60062, 1), (60063, 1), (60065, 2), (60069, 1), (60070, 1), (60071, 1), (60073, 2), (60077, 1), (60078, 1), (60079, 1), (60085, 3), (60086, 1), (60087, 1), (60089, 2), (60094, 1), (60095, 1), (60098, 2), (60101, 1), (60103, 1), (60106, 2), (60109, 1), (60110, 1), (60113, 2), (60114, 2), (60115, 2), (60117, 1), (60118, 1), (60119, 3), (60126, 1), (60127, 1), (60130, 2), (60133, 1), (60134, 1), (60135, 1), (60141, 1), (60142, 1), (60143, 3), (60146, 2), (60149, 1), (60151, 1), (60157, 1), (60158, 1), (60159, 1), (60161, 2), (60166, 3), (60167, 1), (60169, 2), (60171, 2), (60173, 1), (60177, 2), (60178, 2), (60179, 2), (60181, 1), (60182, 1), (60185, 2), (60187, 2), (60189, 1), (60190, 1), (60191, 3), (60193, 2), (60194, 2), (60197, 1), (60198, 1), (60199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero301F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos301F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck301F

#print axioms MonskyCheck301F.sel_zero301F
#print axioms MonskyCheck301F.sel_pos301F
