/-
  bsd/CongruentPoints1123.lean — T39 goal G897: points for congruent curves in 223401–223600 with Tunnell A = 2B
  (n = 223409, 223410, 223465, 223482, 223503, 223509, 223510, 223535, 223570, 223590, 223594, 223599), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1123
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (223409, false, 242064, 5, 2745348684),
   (223410, false, 79350, 1, 58829400),
   (223465, true, 6506775, 1, 16587938400),
   (223482, true, 4081195678, 39, 259818181106680),
   (223503, true, 2011072, 1, 2834279560),
   (223509, false, 892463, 2, 50079601),
   (223510, true, 817614, 1, 711142488),
   (223535, true, 1872985716780025, 29757, 80605176955777263489400),
   (223570, true, 400445, 1, 210233625),
   (223590, true, 2355525, 1, 3598870275),
   (223594, true, 186907702653, 361, 79817450286963543),
   (223599, true, 351975121, 36, 3748048847335)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1123

#print axioms CongruentPoints1123.on_curve
#print axioms CongruentPoints1123.indep
#print axioms CongruentPoints1123.count
