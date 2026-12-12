/-
  bsd/CongruentPoints461.lean — T39 goal G703: points for congruent curves in 91001–91200 with Tunnell A = 2B
  (n = 91001, 91007, 91031, 91059, 91065, 91078, 91083, 91086, 91154, 91177, 91182), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints461
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (91001, true, 2948089, 5, 3219313188),
   (91007, true, 225750625, 49, 852287475600),
   (91031, true, 27737509824, 523, 2035530976940040),
   (91059, false, 22232975, 24, 223993432585),
   (91065, false, 40978340, 29, 414175152950),
   (91078, true, 5069364825625, 4994, 10203855478911082275),
   (91083, true, 712724475, 41, 18583292871360),
   (91086, true, 4197100, 1, 8596500220),
   (91154, true, 126002, 1, 30879024),
   (91177, true, 175273, 1, 62669040),
   (91182, true, 212268, 1, 88314660)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints461

#print axioms CongruentPoints461.on_curve
#print axioms CongruentPoints461.indep
#print axioms CongruentPoints461.count
