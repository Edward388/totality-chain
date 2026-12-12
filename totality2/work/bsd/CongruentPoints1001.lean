/-
  bsd/CongruentPoints1001.lean — T39 goal G885: points for congruent curves in 199001–199200 with Tunnell A = 2B
  (n = 199007, 199034, 199043, 199079, 199113, 199123, 199139, 199167, 199191, 199199), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1001
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (199007, true, 116058092929, 715, 19025883493483092),
   (199034, true, 329725, 1, 150948105),
   (199043, true, 5905735755976225, 82818, 441555911357221450275785),
   (199079, true, 278608870631, 275, 146844403394830596),
   (199113, true, 33118540225, 407, 544984671266740),
   (199123, true, 1695573, 1, 2192598540),
   (199139, false, 108335407, 28, 1170124513767),
   (199167, true, 92667673224025, 14279, 801844150541759621380),
   (199191, false, 8447025, 7, 14212263780),
   (199199, false, 4628624, 57, 1392360549580)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1001

#print axioms CongruentPoints1001.on_curve
#print axioms CongruentPoints1001.indep
#print axioms CongruentPoints1001.count
