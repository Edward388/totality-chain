/-
  bsd/CongruentPoints197.lean — T39 goal G262: points for congruent curves in 38201–38400 with Tunnell A = 2B
  (n = 38211, 38222, 38230, 38239, 38242, 38247, 38270, 38285, 38287, 38309, 38335, 38374, 38383, 38391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints197
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (38211, false, 2337263, 8, 1099991431),
   (38222, true, 113347341, 35, 1098978035889),
   (38230, false, 124820, 7, 660353100),
   (38239, true, 991053361, 151, 14832832252560),
   (38242, false, 1016738, 17, 11096789760),
   (38247, true, 25663737, 14, 124340805765),
   (38270, false, 16820, 3, 44616500),
   (38285, false, 182583440, 71, 844952257500),
   (38287, true, 6591004225, 329, 416082043659360),
   (38309, true, 44109, 1, 4591860),
   (38335, true, 42025, 1, 3530100),
   (38374, false, 22004703, 44, 332860277169),
   (38383, true, 8793911495209, 12825, 18153715072067125948),
   (38391, true, 123465456, 55, 465742566396)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints197

#print axioms CongruentPoints197.on_curve
#print axioms CongruentPoints197.indep
#print axioms CongruentPoints197.count
