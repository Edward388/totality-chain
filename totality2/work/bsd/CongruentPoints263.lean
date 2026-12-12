/-
  bsd/CongruentPoints263.lean — T39 goal G335: points for congruent curves in 51401–51600 with Tunnell A = 2B
  (n = 51405, 51414, 51415, 51430, 51447, 51481, 51485, 51510, 51549, 51555, 51558, 51559, 51562, 51566, 51569, 51585, 51586, 51590, 51591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints263
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (51405, true, 396301725625, 124, 249481347626177875),
   (51414, true, 59532, 1, 7322436),
   (51415, false, 5929, 1, 3932544),
   (51430, true, 475727500, 87, 5964576249500),
   (51447, true, 16495017, 17, 29010698640),
   (51481, true, 1223801123471161, 4991, 42812050879516304307480),
   (51485, true, 75734435, 29, 540743865900),
   (51510, true, 204525, 1, 89513775),
   (51549, true, 174243, 1, 69477408),
   (51555, false, 6069, 1, 3988404),
   (51558, false, 51483, 1, 630765),
   (51559, true, 122247, 1, 38754696),
   (51562, true, 2112012, 1, 3068422140),
   (51566, true, 11618956, 15, 2116700396),
   (51569, true, 18503008769, 374, 2317753445990745),
   (51585, false, 4335, 2, 13582575),
   (51586, true, 89782500165072961, 984632, 22341839719036838036096415),
   (51590, true, 59290, 1, 7114800),
   (51591, true, 757405441, 49, 20563900910020)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints263

#print axioms CongruentPoints263.on_curve
#print axioms CongruentPoints263.indep
#print axioms CongruentPoints263.count
