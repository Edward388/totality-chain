/-
  bsd/CongruentPoints281.lean — T39 goal G354: points for congruent curves in 55001–55200 with Tunnell A = 2B
  (n = 55029, 55042, 55046, 55074, 55087, 55110, 55139, 55151, 55154, 55165, 55167), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints281
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (55029, true, 215475, 1, 96705180),
   (55042, true, 3553225, 8, 876225285),
   (55046, true, 1510728599689, 4472, 1271660054575100325),
   (55074, true, 80802, 1, 16806816),
   (55087, false, 24025, 13, 1442999160),
   (55110, true, 4601685, 1, 9870614325),
   (55139, false, 100071727, 128, 8981596009113),
   (55151, true, 27256120559, 179, 4490362504116300),
   (55154, true, 1037898, 1, 1055888232),
   (55165, true, 7519491, 1, 20619160464),
   (55167, true, 5178961225, 214, 325348673404285)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints281

#print axioms CongruentPoints281.on_curve
#print axioms CongruentPoints281.indep
#print axioms CongruentPoints281.count
