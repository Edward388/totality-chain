/-
  bsd/CongruentPoints522.lean — T39 goal G772: points for congruent curves in 103201–103400 with Tunnell A = 2B
  (n = 103205, 103206, 103270, 103285, 103299, 103306, 103309, 103361, 103362, 103379, 103389, 103394, 103395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints522
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (103205, true, 108045, 1, 10510500),
   (103206, false, 527041524, 89, 14346526299300),
   (103270, false, 9108230, 17, 85774810800),
   (103285, true, 3553225, 4, 5929352325),
   (103299, true, 249501, 1, 113442840),
   (103306, true, 3627134, 5, 4850326152),
   (103309, true, 3771297, 4, 6582850959),
   (103361, true, 1304726641, 87, 37715870740760),
   (103362, false, 1983750, 7, 6563514600),
   (103379, true, 2367571, 1, 3639486480),
   (103389, true, 174243, 1, 58545648),
   (103394, false, 98192, 1, 10147368),
   (103395, true, 3129361, 2, 5487280559)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints522

#print axioms CongruentPoints522.on_curve
#print axioms CongruentPoints522.indep
#print axioms CongruentPoints522.count
