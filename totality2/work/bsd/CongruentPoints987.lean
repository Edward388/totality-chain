/-
  bsd/CongruentPoints987.lean — T39 goal G884: points for congruent curves in 196201–196400 with Tunnell A = 2B
  (n = 196210, 196214, 196237, 196251, 196273, 196285, 196293, 196305, 196321, 196338, 196346, 196365, 196374), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints987
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (196210, false, 17800857935, 4762, 593631463612612425),
   (196214, false, 2351746, 5, 6601663992),
   (196237, false, 715716, 5, 4106007702),
   (196251, true, 6301977, 4, 13716663939),
   (196273, false, 2614689, 5, 6714023316),
   (196285, true, 101579985, 22, 362430120975),
   (196293, true, 217688937, 22, 2889820638675),
   (196305, false, 171396, 1, 39621042),
   (196321, false, 4243712, 17, 116551886352),
   (196338, true, 299538, 1, 123809040),
   (196346, true, 208658, 1, 32256072),
   (196365, true, 18164796, 5, 74537843094),
   (196374, false, 9889070196, 527, 5333639537322180)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints987

#print axioms CongruentPoints987.on_curve
#print axioms CongruentPoints987.indep
#print axioms CongruentPoints987.count
