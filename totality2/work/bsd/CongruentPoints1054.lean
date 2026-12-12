/-
  bsd/CongruentPoints1054.lean — T39 goal G890: points for congruent curves in 209601–209800 with Tunnell A = 2B
  (n = 209643, 209649, 209666, 209670, 209685, 209686, 209698, 209710, 209715, 209757, 209770, 209783), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1054
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (209643, true, 393290268, 43, 1318505623470),
   (209649, true, 108949137, 17, 945128307024),
   (209666, true, 157684158, 7, 1975869944208),
   (209670, true, 5067025, 4, 8548071175),
   (209685, false, 3299415, 4, 1104319125),
   (209686, false, 776258, 3, 1515529736),
   (209698, true, 1196594494180406689, 119470, 1308938198251548695230306863),
   (209710, true, 434160, 1, 250486200),
   (209715, true, 1116225, 2, 778008825),
   (209757, true, 272832, 1, 91130760),
   (209770, false, 4068020, 21, 186403125700),
   (209783, false, 52983, 1, 46722480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1054

#print axioms CongruentPoints1054.on_curve
#print axioms CongruentPoints1054.indep
#print axioms CongruentPoints1054.count
