/-
  bsd/CongruentPoints498.lean — T39 goal G754: points for congruent curves in 98401–98600 with Tunnell A = 2B
  (n = 98410, 98427, 98429, 98430, 98434, 98439, 98454, 98455, 98477, 98531, 98566, 98567, 98571, 98594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints498
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (98410, true, 894010, 3, 115055200),
   (98427, true, 28954762725, 241, 4829986625466240),
   (98429, true, 238806118942609, 36890, 3055153794064020232977),
   (98430, false, 19306730, 73, 2303208099800),
   (98434, true, 213616, 1, 87623640),
   (98439, true, 10018833, 4, 31317835527),
   (98454, true, 118629, 1, 22793715),
   (98455, true, 2798142745225, 1173, 4675146702362676100),
   (98477, true, 23138737, 12, 87951654505),
   (98531, true, 7130677, 7, 14012706156),
   (98566, true, 10990109, 1, 36432211335),
   (98567, true, 255367, 1, 119046480),
   (98571, true, 789525, 1, 696045240),
   (98594, false, 97344, 1, 4882800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints498

#print axioms CongruentPoints498.on_curve
#print axioms CongruentPoints498.indep
#print axioms CongruentPoints498.count
