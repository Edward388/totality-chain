/-
  bsd/CongruentPoints684.lean — T39 goal G839: points for congruent curves in 135601–135800 with Tunnell A = 2B
  (n = 135609, 135651, 135654, 135655, 135663, 135705, 135713, 135751, 135785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints684
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (135609, false, 1127756352, 709, 2288912465092968),
   (135651, false, 641677959, 854, 2506040970022395),
   (135654, true, 3370029, 1, 6181563375),
   (135655, true, 2227451776225, 1533, 3290168502179509600),
   (135663, false, 7195602519, 985, 11148527876439996),
   (135705, true, 2247225, 2, 3269002725),
   (135713, true, 9228484225, 79, 882792597543360),
   (135751, true, 8497363644, 41, 783014211087570),
   (135785, false, 1219985, 3, 78720200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints684

#print axioms CongruentPoints684.on_curve
#print axioms CongruentPoints684.indep
#print axioms CongruentPoints684.count
