/-
  bsd/CongruentPoints877.lean — T39 goal G873: points for congruent curves in 174201–174400 with Tunnell A = 2B
  (n = 174202, 174233, 174234, 174245, 174265, 174270, 174305, 174307, 174329, 174335, 174369, 174370), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints877
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (174202, false, 136367, 2, 252340935),
   (174233, false, 3579664, 5, 4695522084),
   (174234, true, 263538, 1, 101503512),
   (174245, false, 8077205, 7, 7863931200),
   (174265, true, 309465, 1, 142264200),
   (174270, true, 28379108521, 216, 4580357779000981),
   (174305, true, 24375015625, 122, 3783932495191875),
   (174307, false, 709407475, 151, 104156301096120),
   (174329, true, 174268078191085425625, 2234512, 2300495273756120965765163064675),
   (174335, false, 44100, 1, 35419650),
   (174369, false, 752043503, 124, 70573155670009),
   (174370, true, 179564, 1, 18168612)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints877

#print axioms CongruentPoints877.on_curve
#print axioms CongruentPoints877.indep
#print axioms CongruentPoints877.count
