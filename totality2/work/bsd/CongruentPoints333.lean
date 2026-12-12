/-
  bsd/CongruentPoints333.lean — T39 goal G424: points for congruent curves in 65401–65600 with Tunnell A = 2B
  (n = 65410, 65422, 65455, 65458, 65473, 65477, 65481, 65485, 65490, 65494, 65527, 65535, 65570, 65571, 65586), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints333
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (65410, true, 445210, 1, 293838600),
   (65422, true, 255150, 1, 124573680),
   (65455, true, 70225, 1, 6741600),
   (65458, true, 1045458, 1, 1066858800),
   (65473, false, 9025, 1, 6160560),
   (65477, true, 18113578560025, 16498, 13781478541510225845),
   (65481, false, 933156, 5, 1299286422),
   (65485, false, 15571115, 17, 42445412100),
   (65490, true, 5795865, 2, 13939055325),
   (65494, true, 34086650, 11, 193557633360),
   (65527, false, 804447, 8, 3691545585),
   (65535, true, 66049, 1, 2113568),
   (65570, true, 203350, 1, 86801400),
   (65571, true, 5191659, 5, 11224140048),
   (65586, false, 596594192, 281, 125649913891528)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints333

#print axioms CongruentPoints333.on_curve
#print axioms CongruentPoints333.indep
#print axioms CongruentPoints333.count
