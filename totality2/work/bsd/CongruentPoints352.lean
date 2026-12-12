/-
  bsd/CongruentPoints352.lean — T39 goal G483: points for congruent curves in 69201–69400 with Tunnell A = 2B
  (n = 69222, 69223, 69230, 69258, 69269, 69285, 69303, 69315, 69326, 69338, 69342, 69366, 69391, 69394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints352
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (69222, false, 1603643, 941, 77620643017885),
   (69223, true, 712327, 1, 598354680),
   (69230, true, 409446, 1, 258223944),
   (69258, true, 1524258, 1, 1879918200),
   (69269, true, 470074303352809, 14350, 10187080341770659307373),
   (69285, true, 208444, 1, 89755478),
   (69303, true, 117975, 1, 32792760),
   (69315, true, 69360, 1, 657900),
   (69326, true, 69938, 1, 2441472),
   (69338, false, 1850, 31, 2866028880),
   (69342, false, 1194375, 8, 4671105075),
   (69366, true, 24301222, 3, 119756422016),
   (69391, false, 804447, 4, 686316687),
   (69394, true, 291737, 2, 48497379)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints352

#print axioms CongruentPoints352.on_curve
#print axioms CongruentPoints352.indep
#print axioms CongruentPoints352.count
