/-
  bsd/CongruentPoints308.lean — T39 goal G383: points for congruent curves in 60401–60600 with Tunnell A = 2B
  (n = 60405, 60410, 60415, 60442, 60445, 60469, 60473, 60485, 60490, 60494, 60495, 60510, 60514, 60554, 60574, 60595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints308
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (60405, false, 394805, 3, 234831700),
   (60410, true, 21184940, 17, 55233059700),
   (60415, true, 69660, 1, 9152550),
   (60442, true, 643653657725, 3047, 252933152355610935),
   (60445, false, 737891, 15, 11665378648),
   (60469, false, 56644, 1, 5037270),
   (60473, true, 27065356353, 17, 4452670248755820),
   (60485, false, 3407716, 41, 187587128898),
   (60490, true, 546526, 3, 35519176),
   (60494, false, 48223, 4, 212285199),
   (60495, false, 106929, 17, 5716852056),
   (60510, false, 56454, 1, 5175144),
   (60514, false, 106485759, 260, 42198900147711),
   (60554, true, 451673, 2, 256214973),
   (60574, true, 954529, 2, 902029905),
   (60595, true, 113621445, 41, 536614039500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints308

#print axioms CongruentPoints308.on_curve
#print axioms CongruentPoints308.indep
#print axioms CongruentPoints308.count
