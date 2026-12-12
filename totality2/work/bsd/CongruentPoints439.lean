/-
  bsd/CongruentPoints439.lean — T39 goal G663: points for congruent curves in 86601–86800 with Tunnell A = 2B
  (n = 86614, 86619, 86655, 86658, 86663, 86666, 86671, 86674, 86682, 86686, 86705, 86710, 86749, 86759, 86790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints439
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (86614, true, 236282992, 51, 1095289809416),
   (86619, false, 85683, 1, 3717324),
   (86655, true, 7088032380, 259, 341468314322850),
   (86658, true, 2917486, 5, 3337603984),
   (86663, true, 8094025, 7, 19603802520),
   (86666, true, 28773147127479049, 155956, 4867573107072647386922085),
   (86671, true, 105625, 1, 19620900),
   (86674, true, 45807209, 4, 309885768885),
   (86682, true, 421350, 1, 267654240),
   (86686, true, 106713225, 22, 1013593299195),
   (86705, true, 141100781602225, 33968, 1181960932825676373225),
   (86710, true, 817521890, 17, 23363879701800),
   (86749, false, 10933, 1, 8998236),
   (86759, true, 4035933841, 201, 127100603817980),
   (86790, true, 87846, 1, 4024944)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints439

#print axioms CongruentPoints439.on_curve
#print axioms CongruentPoints439.indep
#print axioms CongruentPoints439.count
