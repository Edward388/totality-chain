/-
  bsd/CongruentPoints750.lean — T39 goal G846: points for congruent curves in 148801–149000 with Tunnell A = 2B
  (n = 148818, 148827, 148890, 148902, 148903, 148915, 148929, 148962, 148969, 148971, 148985), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints750
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (148818, false, 98192, 9, 3777149080),
   (148827, true, 174748, 1, 38284190),
   (148890, false, 600635, 3, 928347875),
   (148902, true, 30513525, 1, 168551802405),
   (148903, false, 636804, 5, 2926826994),
   (148915, true, 689585, 2, 288521025),
   (148929, false, 9537, 1, 14514192),
   (148962, true, 1503162, 1, 1833857640),
   (148969, true, 280803548281, 857, 137040712547135880),
   (148971, true, 1906887381, 31, 83034807055200),
   (148985, true, 24416495103025, 12681, 23272518057981777100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints750

#print axioms CongruentPoints750.on_curve
#print axioms CongruentPoints750.indep
#print axioms CongruentPoints750.count
