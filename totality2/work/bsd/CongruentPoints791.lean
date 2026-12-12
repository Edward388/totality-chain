/-
  bsd/CongruentPoints791.lean — T39 goal G855: points for congruent curves in 157001–157200 with Tunnell A = 2B
  (n = 157009, 157017, 157042, 157066, 157071, 157093, 157097), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints791
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (157009, true, 106575498778681, 10922, 1083113057219298081765),
   (157017, true, 241352388203401225, 1239646, 2662982408660628440907235),
   (157042, true, 1182239473, 12, 40642341224905),
   (157066, false, 59150, 3, 343495880),
   (157071, true, 40814989372921, 10051, 240240734983206600400),
   (157093, true, 533263602001, 590, 387362315842958001),
   (157097, true, 3287922045564025, 70216, 183225067823410667407155)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints791

#print axioms CongruentPoints791.on_curve
#print axioms CongruentPoints791.indep
#print axioms CongruentPoints791.count
