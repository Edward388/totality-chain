/-
  bsd/CongruentPoints907.lean — T39 goal G876: points for congruent curves in 180201–180400 with Tunnell A = 2B
  (n = 180206, 180219, 180245, 180251, 180255, 180265, 180277, 180285, 180390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints907
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (180206, true, 35176890438, 151, 6552440498879352),
   (180219, false, 46656, 1, 37600200),
   (180245, true, 41705920, 3, 269133515000),
   (180251, true, 485394493131, 859, 325232383282310100),
   (180255, true, 720299160255, 29, 611321053796984700),
   (180265, true, 7876133538025, 3963, 20626548238165849100),
   (180277, true, 57902315641, 460, 10481910985941939),
   (180285, true, 672105625, 42, 15350304107125),
   (180390, true, 183750, 1, 14994000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints907

#print axioms CongruentPoints907.on_curve
#print axioms CongruentPoints907.indep
#print axioms CongruentPoints907.count
