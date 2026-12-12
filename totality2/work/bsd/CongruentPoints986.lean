/-
  bsd/CongruentPoints986.lean — T39 goal G884: points for congruent curves in 196001–196200 with Tunnell A = 2B
  (n = 196014, 196027, 196095, 196134, 196157, 196185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints986
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (196014, true, 10052718, 7, 9409344048),
   (196027, true, 1967173, 1, 2745344160),
   (196095, true, 567902409649, 681, 422444395788284168),
   (196134, false, 2663424, 5, 6718810176),
   (196157, true, 26695357, 1, 137924645040),
   (196185, true, 1413721, 2, 1398170069)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints986

#print axioms CongruentPoints986.on_curve
#print axioms CongruentPoints986.indep
#print axioms CongruentPoints986.count
