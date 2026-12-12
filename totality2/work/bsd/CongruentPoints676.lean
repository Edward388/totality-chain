/-
  bsd/CongruentPoints676.lean — T39 goal G839: points for congruent curves in 134001–134200 with Tunnell A = 2B
  (n = 134026, 134030, 134043, 134054, 134079, 134090, 134106, 134123, 134130, 134134, 134139, 134151, 134159, 134166, 134178), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints676
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (134026, true, 140524, 1, 15833460),
   (134030, false, 1245242831, 552, 1440473324335703),
   (134043, true, 65815113, 22, 89837629245),
   (134054, false, 675314, 3, 821593880),
   (134079, true, 527048775, 59, 5620822926840),
   (134090, true, 15634894, 7, 56097999672),
   (134106, false, 7098, 1, 11282544),
   (134123, false, 99275, 1, 28415640),
   (134130, false, 20816670, 13, 40936618800),
   (134134, true, 3947454, 5, 4137853608),
   (134139, true, 1187836225, 38, 40390810876295),
   (134151, true, 12235107804, 205, 1201121789040342),
   (134159, false, 1004663, 39, 204528562876),
   (134166, false, 736898, 3, 821144744),
   (134178, true, 6301977, 4, 14874035715)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints676

#print axioms CongruentPoints676.on_curve
#print axioms CongruentPoints676.indep
#print axioms CongruentPoints676.count
