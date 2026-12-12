/-
  bsd/CongruentPoints1079.lean — T39 goal G893: points for congruent curves in 214601–214800 with Tunnell A = 2B
  (n = 214602, 214629, 214638, 214645, 214647, 214649, 214662, 214721, 214754), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1079
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (214602, true, 663607006, 45, 12919484821096),
   (214629, false, 69629, 1, 53571700),
   (214638, false, 5200614, 5, 3014240616),
   (214645, true, 1266515779835881, 31820, 44404382956022248519029),
   (214647, true, 348388394172, 407, 204560537597153010),
   (214649, true, 102677689, 17, 829084086600),
   (214662, true, 1137150, 1, 1190823480),
   (214721, false, 2588953679, 174, 303414599192705),
   (214754, false, 63504, 1, 51697800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1079

#print axioms CongruentPoints1079.on_curve
#print axioms CongruentPoints1079.indep
#print axioms CongruentPoints1079.count
