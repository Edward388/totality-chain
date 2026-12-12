/-
  bsd/CongruentPoints103.lean — T39 goal G161: points for congruent curves in 19401–19600 with Tunnell A = 2B
  (n = 19401, 19402, 19405, 19415, 19430, 19437, 19446, 19461, 19470, 19495, 19511, 19537, 19558, 19561, 19565, 19569, 19581, 19598, 19599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints103
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (19401, true, 17305692, 23, 57965415354),
   (19402, true, 2250009, 10, 1709058723),
   (19405, true, 99405, 1, 30738000),
   (19415, true, 77427194735, 919, 21056024351646900),
   (19430, true, 22445, 1, 1683375),
   (19437, true, 1040763, 1, 1061578260),
   (19446, false, 16854, 1, 1259280),
   (19461, true, 747003, 1, 645410592),
   (19470, true, 6061005, 11, 13748324625),
   (19495, true, 103547577243889, 61977, 727739871848056582012),
   (19511, true, 62686639129, 1267, 13595559620455380),
   (19537, true, 19663, 1, 311640),
   (19558, false, 42350, 39, 6121811080),
   (19561, false, 49824391, 1513, 316074631154640),
   (19565, true, 4974515, 1, 11094883800),
   (19569, false, 184041, 5, 194460552),
   (19581, true, 12878834901, 473, 1374399088271820),
   (19598, true, 19602, 1, 55440),
   (19599, true, 29258487, 1, 158262382404)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints103

#print axioms CongruentPoints103.on_curve
#print axioms CongruentPoints103.indep
#print axioms CongruentPoints103.count
