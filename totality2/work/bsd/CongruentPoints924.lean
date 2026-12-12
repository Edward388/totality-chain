/-
  bsd/CongruentPoints924.lean — T39 goal G877: points for congruent curves in 183601–183800 with Tunnell A = 2B
  (n = 183606, 183610, 183617, 183630, 183631, 183651, 183657, 183666, 183702, 183711, 183729, 183770), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints924
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (183606, true, 26378062, 7, 127353283336),
   (183610, true, 240254, 1, 75949608),
   (183617, true, 3322558064, 95, 165996577269012),
   (183630, false, 6072020, 41, 760490695900),
   (183631, true, 502681, 1, 331769460),
   (183651, true, 184093, 1, 5470192),
   (183657, true, 3380841025, 71, 189064730646820),
   (183666, true, 183750, 1, 2381400),
   (183702, false, 5597858, 11, 50895805240),
   (183711, true, 60053433, 4, 464821183827),
   (183729, true, 2568657, 1, 4106249784),
   (183770, true, 449650, 1, 275185800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints924

#print axioms CongruentPoints924.on_curve
#print axioms CongruentPoints924.indep
#print axioms CongruentPoints924.count
