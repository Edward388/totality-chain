/-
  bsd/CongruentPoints118.lean — T39 goal G177: points for congruent curves in 22401–22600 with Tunnell A = 2B
  (n = 22407, 22466, 22470, 22471, 22490, 22494, 22495, 22519, 22523, 22534, 22557, 22586), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints118
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (22407, false, 6564228, 661, 25082935660530),
   (22466, false, 22846606, 35, 73340107728),
   (22470, true, 28350, 1, 2910600),
   (22471, true, 50163904729, 1343, 6620487759699240),
   (22490, true, 610090, 3, 449540000),
   (22494, false, 15053063, 26, 8344811539),
   (22495, true, 29324850025, 118, 5021447482182675),
   (22519, false, 7056, 1, 1796340),
   (22523, true, 93661841034612841, 1655090, 21566588506165963681314861),
   (22534, true, 13362662, 17, 42653617104),
   (22557, false, 507, 1, 507780),
   (22586, false, 947807, 24, 12631825423)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints118

#print axioms CongruentPoints118.on_curve
#print axioms CongruentPoints118.indep
#print axioms CongruentPoints118.count
