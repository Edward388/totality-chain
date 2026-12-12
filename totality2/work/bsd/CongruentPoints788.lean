/-
  bsd/CongruentPoints788.lean — T39 goal G855: points for congruent curves in 156401–156600 with Tunnell A = 2B
  (n = 156401, 156410, 156433, 156442, 156479, 156486, 156507, 156530, 156531, 156541, 156565, 156578, 156585), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints788
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (156401, true, 1203881809, 79, 24450009935520),
   (156410, false, 10000, 1, 15609000),
   (156433, false, 7471775, 7, 4677427560),
   (156442, false, 631774, 5, 3067840776),
   (156479, true, 452929, 1, 286051920),
   (156486, false, 33792, 1, 28087488),
   (156507, true, 808369810104025, 57362, 17716191560256698014805),
   (156530, false, 242119383066, 1721, 194545202531580648),
   (156531, false, 7517667, 7, 4170723768),
   (156541, true, 881573, 1, 814573452),
   (156565, false, 116964, 1, 35594334),
   (156578, true, 12298878, 7, 33710387040),
   (156585, false, 54665, 1, 34307000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints788

#print axioms CongruentPoints788.on_curve
#print axioms CongruentPoints788.indep
#print axioms CongruentPoints788.count
