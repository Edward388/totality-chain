/-
  bsd/CongruentPoints402.lean — T39 goal G613: points for congruent curves in 79201–79400 with Tunnell A = 2B
  (n = 79205, 79211, 79215, 79230, 79285, 79315, 79322, 79339, 79365, 79386), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints402
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (79205, true, 107036955, 17, 1081771368600),
   (79211, true, 4250851, 3, 8640101800),
   (79215, true, 44272860, 1, 294581637450),
   (79230, true, 93750, 1, 15345000),
   (79285, true, 147293215165, 207, 56514327479456300),
   (79315, true, 87725, 1, 11101200),
   (79322, true, 2915778229225, 4628, 4046365149815038965),
   (79339, true, 5465313, 8, 4725972783),
   (79365, true, 51602265, 4, 370571154525),
   (79386, false, 22095366, 25, 208822141152)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints402

#print axioms CongruentPoints402.on_curve
#print axioms CongruentPoints402.indep
#print axioms CongruentPoints402.count
