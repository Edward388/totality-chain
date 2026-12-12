/-
  bsd/CongruentPoints227.lean — T39 goal G296: points for congruent curves in 44201–44400 with Tunnell A = 2B
  (n = 44205, 44239, 44270, 44274, 44287, 44303, 44310, 44319, 44335, 44341, 44359, 44374, 44390, 44393), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints227
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (44205, true, 177241, 2, 5139989),
   (44239, true, 189467654325625, 55503, 1811786735679130796300),
   (44270, false, 1790731, 17, 16952208747),
   (44274, false, 56560223, 56, 953623353871),
   (44287, false, 758641, 5, 702384852),
   (44303, true, 26884225, 23, 68296902960),
   (44310, true, 10685040, 11, 30211950600),
   (44319, true, 205953, 2, 47575143),
   (44335, true, 383572225, 93, 186962718700),
   (44341, true, 824131, 3, 654595480),
   (44359, true, 6874567, 1, 18024323856),
   (44374, false, 17424, 1, 5386920),
   (44390, true, 19976926, 15, 77327497576),
   (44393, false, 346068567, 287, 67718228969040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints227

#print axioms CongruentPoints227.on_curve
#print axioms CongruentPoints227.indep
#print axioms CongruentPoints227.count
