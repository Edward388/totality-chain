/-
  bsd/CongruentPoints295.lean — T39 goal G368: points for congruent curves in 57801–58000 with Tunnell A = 2B
  (n = 57805, 57815, 57819, 57822, 57831, 57855, 57865, 57885, 57891, 57907, 57909, 57921, 57926, 57930, 57939, 57999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints295
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (57805, true, 2733721225, 118, 136597052050275),
   (57815, true, 3117998385, 82, 172747515914175),
   (57819, true, 62774801401, 1036, 2371849294319245),
   (57822, true, 9192525, 11, 18077969295),
   (57831, true, 81756899151, 895, 19262266769872476),
   (57855, true, 2564905, 2, 4091023475),
   (57865, true, 143775, 1, 49905900),
   (57885, true, 1822189513225, 5054, 1437649398192319325),
   (57891, true, 15177309, 1, 59127430320),
   (57907, true, 383637778225, 918, 235689252418576385),
   (57909, false, 85683, 7, 830216556),
   (57921, true, 2637921, 1, 4283393400),
   (57926, false, 628331, 5, 1034230197),
   (57930, true, 1507005, 1, 1848633975),
   (57939, true, 504525, 1, 355992840),
   (57999, true, 47363505048559561, 654306, 8777750596091233176610115)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints295

#print axioms CongruentPoints295.on_curve
#print axioms CongruentPoints295.indep
#print axioms CongruentPoints295.count
