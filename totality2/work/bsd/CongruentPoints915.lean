/-
  bsd/CongruentPoints915.lean — T39 goal G876: points for congruent curves in 181801–182000 with Tunnell A = 2B
  (n = 181806, 181830, 181831, 181846, 181858, 181865, 181905, 181929, 181955, 181961, 181963, 181999), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints915
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (181806, true, 295788, 1, 126893052),
   (181830, false, 1830270, 37, 336755601000),
   (181831, false, 45369, 1, 37505040),
   (181846, false, 147591, 10, 6985852077),
   (181858, false, 222173991, 50, 5912447217027),
   (181865, true, 2839445220738025, 48008, 149646296646229622836725),
   (181905, true, 14333621844529, 6606, 45184611946573601983),
   (181929, true, 732633, 2, 72530667),
   (181955, true, 290405, 1, 121970100),
   (181961, true, 164765363569, 814, 45584070708463455),
   (181963, true, 1767475, 1, 2337308940),
   (181999, true, 198927, 1, 35815416)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints915

#print axioms CongruentPoints915.on_curve
#print axioms CongruentPoints915.indep
#print axioms CongruentPoints915.count
