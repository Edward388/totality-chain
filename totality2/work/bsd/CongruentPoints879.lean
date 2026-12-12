/-
  bsd/CongruentPoints879.lean — T39 goal G873: points for congruent curves in 174601–174800 with Tunnell A = 2B
  (n = 174629, 174630, 174641, 174709, 174719, 174730, 174777, 174790, 174794), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints879
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (174629, true, 229957, 1, 71746584),
   (174630, true, 1818045, 1, 2440024425),
   (174641, true, 461089729, 41, 7634836809600),
   (174709, true, 2456203, 3, 2957268412),
   (174719, true, 674108323681, 1899, 196761440005303420),
   (174730, true, 423850, 1, 251403600),
   (174777, false, 2304324, 5, 5635433826),
   (174790, false, 61316794, 127, 22070440295904),
   (174794, false, 2202256, 5, 5601123528)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints879

#print axioms CongruentPoints879.on_curve
#print axioms CongruentPoints879.indep
#print axioms CongruentPoints879.count
