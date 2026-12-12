/-
  bsd/CongruentPoints464.lean — T39 goal G706: points for congruent curves in 91601–91800 with Tunnell A = 2B
  (n = 91605, 91606, 91610, 91639, 91663, 91670, 91686, 91705, 91743, 91749, 91765), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints464
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (91605, false, 111198395, 71, 4726217988800),
   (91606, true, 4491628, 7, 344015412),
   (91610, true, 39164410, 1, 245095983600),
   (91639, true, 30520439401, 479, 3864863591809080),
   (91663, true, 58398105649, 795, 1776969778332268),
   (91670, false, 69620, 1, 15735300),
   (91686, false, 51869142, 61, 2428504779168),
   (91705, true, 6731382025, 58, 551695949544675),
   (91743, true, 26727900, 11, 125698901670),
   (91749, false, 2286144, 5, 281735496),
   (91765, true, 2285754505489225, 89838, 103385364567392972404675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints464

#print axioms CongruentPoints464.on_curve
#print axioms CongruentPoints464.indep
#print axioms CongruentPoints464.count
