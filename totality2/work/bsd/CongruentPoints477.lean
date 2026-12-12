/-
  bsd/CongruentPoints477.lean — T39 goal G722: points for congruent curves in 94201–94400 with Tunnell A = 2B
  (n = 94205, 94206, 94245, 94270, 94274, 94285, 94313, 94326, 94335, 94341, 94361, 94385, 94394, 94395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints477
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (94205, false, 262205, 3, 412864100),
   (94206, false, 94178, 1, 704816),
   (94245, true, 13112212605, 167, 1470985661580300),
   (94270, true, 148720, 1, 44358600),
   (94274, false, 45602, 1, 17619888),
   (94285, true, 3262261, 3, 5689383184),
   (94313, true, 8566655803225, 8946, 11858745200795915435),
   (94326, false, 3585174, 7, 5523301440),
   (94335, false, 67335, 2, 96344325),
   (94341, true, 34754304, 5, 204413955408),
   (94361, true, 284089, 1, 142822680),
   (94385, true, 165740060, 37, 1336279233750),
   (94394, true, 3516122, 1, 6590818416),
   (94395, true, 1854405, 1, 2521990800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints477

#print axioms CongruentPoints477.on_curve
#print axioms CongruentPoints477.indep
#print axioms CongruentPoints477.count
