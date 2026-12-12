/-
  bsd/CongruentPoints174.lean — T39 goal G237: points for congruent curves in 33601–33800 with Tunnell A = 2B
  (n = 33605, 33630, 33649, 33670, 33695, 33710, 33711, 33719, 33726, 33735, 33745, 33769, 33774, 33779, 33781, 33785, 33787, 33790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints174
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (33605, true, 37180, 1, 3067350),
   (33630, true, 381357474, 65, 6911083162368),
   (33649, true, 1792252, 3, 2364876514),
   (33670, true, 2813850, 1, 4719764400),
   (33695, true, 2146225, 7, 2008866600),
   (33710, false, 90, 1, 319800),
   (33711, true, 2047947034225, 2838, 2904873642649391905),
   (33719, false, 14778463, 116, 1743310732401),
   (33726, true, 35574, 1, 2134440),
   (33735, true, 7751922025, 477, 95481771991100),
   (33745, false, 24336, 1, 3646812),
   (33769, true, 52993546899912529, 150403, 12198020457371908447805160),
   (33774, false, 28227, 1, 3115737),
   (33779, true, 66848913, 4, 546546767943),
   (33781, true, 37741788469, 725, 6470066727567828),
   (33785, true, 1357225, 6, 701685325),
   (33787, true, 1221025, 6, 118180855),
   (33790, false, 4499991, 14, 10307967573)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints174

#print axioms CongruentPoints174.on_curve
#print axioms CongruentPoints174.indep
#print axioms CongruentPoints174.count
