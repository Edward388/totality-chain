/-
  bsd/CongruentPoints198.lean — T39 goal G263: points for congruent curves in 38401–38600 with Tunnell A = 2B
  (n = 38409, 38410, 38415, 38419, 38431, 38454, 38467, 38471, 38479, 38527, 38531, 38533, 38542, 38566, 38570, 38591, 38595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints198
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (38409, true, 170097, 2, 30107169),
   (38410, false, 9610, 1, 3645600),
   (38415, true, 38809, 1, 1086652),
   (38419, true, 3411772, 3, 6269430986),
   (38431, true, 2255310129361, 6937, 1938524031231637200),
   (38454, true, 235248, 1, 112566168),
   (38467, true, 372514428, 53, 6880651913850),
   (38471, true, 135233641, 23, 1554722409240),
   (38479, false, 24367, 1, 4648728),
   (38527, false, 682276, 5, 561561882),
   (38531, true, 113162554808521, 40222, 1004694578186401755645),
   (38533, true, 3563279152225, 3368, 6675479871502670865),
   (38542, false, 19328750, 23, 28525879200),
   (38566, true, 67606198, 13, 553289124432),
   (38570, true, 129605, 1, 44544675),
   (38591, true, 215766721, 66, 1986920731655),
   (38595, false, 1734605, 9, 3425388400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints198

#print axioms CongruentPoints198.on_curve
#print axioms CongruentPoints198.indep
#print axioms CongruentPoints198.count
