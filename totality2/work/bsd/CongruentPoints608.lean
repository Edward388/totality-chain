/-
  bsd/CongruentPoints608.lean — T39 goal G815: points for congruent curves in 120401–120600 with Tunnell A = 2B
  (n = 120414, 120445, 120479, 120514, 120530, 120534, 120553, 120554, 120570, 120585, 120594, 120595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints608
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (120414, true, 212268, 1, 80538948),
   (120445, true, 488189, 1, 330555888),
   (120479, true, 115944290919, 235, 39414661529606928),
   (120514, true, 16651821104810504209, 11608484, 15016911643291382885912663175),
   (120530, false, 2238016, 5, 3018422352),
   (120534, true, 434166, 1, 274831920),
   (120553, false, 2944656, 5, 1101642828),
   (120554, false, 1914703, 4, 322823319),
   (120570, false, 25230, 23, 10131028200),
   (120585, true, 3493401025, 169, 34591353740900),
   (120594, true, 237606, 1, 99794520),
   (120595, true, 525625, 2, 151369125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints608

#print axioms CongruentPoints608.on_curve
#print axioms CongruentPoints608.indep
#print axioms CongruentPoints608.count
