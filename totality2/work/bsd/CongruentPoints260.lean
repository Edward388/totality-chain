/-
  bsd/CongruentPoints260.lean — T39 goal G332: points for congruent curves in 50801–51000 with Tunnell A = 2B
  (n = 50801, 50806, 50809, 50818, 50830, 50838, 50851, 50861, 50882, 50910, 50915, 50921, 50953, 50955), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints260
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (50801, true, 1885129, 2, 2573201085),
   (50806, true, 67927622, 11, 557549921376),
   (50809, true, 688231, 3, 426703220),
   (50818, true, 985663469693504449, 2457680, 929911971308999807661402207),
   (50830, false, 4456244, 19, 37576116396),
   (50838, false, 11163, 1, 5240205),
   (50851, true, 12872899, 1, 46186085400),
   (50861, true, 14291941, 9, 51736826420),
   (50882, true, 520182, 1, 373375080),
   (50910, true, 126960, 1, 41441400),
   (50915, true, 112608085, 23, 1160278095900),
   (50921, true, 5880299205905881, 28858, 450907899369142898600085),
   (50953, true, 197824225, 57, 1523236743260),
   (50955, false, 11265005, 107, 1957668142600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints260

#print axioms CongruentPoints260.on_curve
#print axioms CongruentPoints260.indep
#print axioms CongruentPoints260.count
