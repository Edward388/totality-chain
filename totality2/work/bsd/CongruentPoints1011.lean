/-
  bsd/CongruentPoints1011.lean — T39 goal G886: points for congruent curves in 201001–201200 with Tunnell A = 2B
  (n = 201066, 201090, 201091, 201135, 201143, 201173, 201190, 201198), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1011
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (201066, false, 23976143, 12, 79476499241),
   (201090, false, 6678150, 121, 7608309697800),
   (201091, true, 312038389, 27, 4865878632160),
   (201135, true, 9770334025, 4, 965748614313275),
   (201143, false, 126025, 1, 55652640),
   (201173, true, 27498268, 3, 143884687310),
   (201190, true, 951390, 1, 906991800),
   (201198, false, 19939974, 365, 119693774334024)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1011

#print axioms CongruentPoints1011.on_curve
#print axioms CongruentPoints1011.indep
#print axioms CongruentPoints1011.count
