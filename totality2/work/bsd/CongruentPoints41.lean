/-
  bsd/CongruentPoints41.lean — T39 goal G95: points for congruent curves in 7401–7600 with Tunnell A = 2B
  (n = 7410, 7415, 7417, 7426, 7429, 7430, 7446, 7449, 7455, 7462, 7469, 7473, 7494, 7495, 7498, 7503, 7511, 7527, 7535, 7561, 7565, 7579, 7585, 7589, 7590, 7591, 7599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints41
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (7410, true, 610090, 9, 85412600),
   (7415, true, 453903025, 129, 9306216171100),
   (7417, true, 2311874635225, 17304, 976599710046158435),
   (7426, false, 204711743, 168, 643318766369),
   (7429, false, 201571, 7, 136089780),
   (7430, false, 204020, 23, 1772943900),
   (7446, false, 385442, 11, 505584008),
   (7449, true, 474721, 2, 326437865),
   (7455, true, 143775, 1, 54442800),
   (7462, true, 679042, 3, 556814440),
   (7469, true, 8019, 1, 261360),
   (7473, true, 20727, 1, 2783340),
   (7494, true, 63948, 1, 16059708),
   (7495, true, 114169225, 122, 259529941725),
   (7498, false, 190463, 12, 463819265),
   (7503, true, 1075369, 10, 798872653),
   (7511, true, 1151329, 8, 1122545775),
   (7527, false, 900, 1, 224190),
   (7535, true, 401480640625, 3894, 243869498792849375),
   (7561, true, 154526305201321, 124031, 1264588889176363839480),
   (7565, true, 673285, 9, 228916900),
   (7579, true, 80613, 1, 22786608),
   (7585, false, 5184, 1, 398664),
   (7589, false, 828100, 97, 64974090090),
   (7590, true, 640090, 1, 512072000),
   (7591, true, 83168215321, 2863, 15914828394518040),
   (7599, true, 22201, 1, 3108140)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 27 := rfl

end CongruentPoints41

#print axioms CongruentPoints41.on_curve
#print axioms CongruentPoints41.indep
#print axioms CongruentPoints41.count
