/-
  bsd/CongruentPoints935.lean — T39 goal G878: points for congruent curves in 185801–186000 with Tunnell A = 2B
  (n = 185806, 185815, 185817, 185822, 185845, 185847, 185934, 185946, 185962, 185965, 185991, 185997, 185998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints935
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (185806, true, 141491269, 1, 1683038644755),
   (185815, true, 119083657225, 799, 3605266882768200),
   (185817, false, 119025, 1, 49228740),
   (185822, false, 112896, 5, 1560443808),
   (185845, true, 819025, 2, 311125425),
   (185847, true, 241027803084930625, 434313, 117073323063456480764587700),
   (185934, false, 2470040223, 1544, 22029197369998959),
   (185946, true, 24847404, 7, 115229658060),
   (185962, false, 158758775, 176, 72552671604315),
   (185965, true, 3117465, 2, 5345313675),
   (185991, true, 15561247, 9, 15374512036),
   (185997, true, 5552064, 5, 7148359512),
   (185998, true, 1187836225, 56, 35662998954015)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints935

#print axioms CongruentPoints935.on_curve
#print axioms CongruentPoints935.indep
#print axioms CongruentPoints935.count
