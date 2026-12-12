/-
  bsd/CongruentPoints125.lean — T39 goal G184: points for congruent curves in 23801–24000 with Tunnell A = 2B
  (n = 23807, 23834, 23849, 23870, 23871, 23874, 23883, 23903, 23907, 23929, 23938, 23941, 23959, 23970, 23982), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints125
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (23807, true, 224287, 3, 31400180),
   (23834, false, 913051098, 1223, 1076849224611504),
   (23849, true, 5595102967609, 9703, 12122197531733674440),
   (23870, true, 97216, 1, 29383536),
   (23871, true, 1540081, 8, 241430345),
   (23874, true, 179574, 1, 75421080),
   (23883, true, 53067, 1, 10916640),
   (23903, true, 2634684272, 251, 110968259095980),
   (23907, true, 24843, 1, 1064700),
   (23929, true, 5129352350533009, 444139, 143770951426417686541560),
   (23938, false, 146882, 17, 2650770240),
   (23941, true, 161003225, 22, 2037624614955),
   (23959, true, 2286848041, 95, 108869404135536),
   (23970, true, 66270, 1, 15904800),
   (23982, true, 1023414, 5, 839060712)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints125

#print axioms CongruentPoints125.on_curve
#print axioms CongruentPoints125.indep
#print axioms CongruentPoints125.count
