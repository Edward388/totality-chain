/-
  bsd/CongruentPoints273.lean — T39 goal G345: points for congruent curves in 53401–53600 with Tunnell A = 2B
  (n = 53409, 53421, 53430, 53445, 53454, 53490, 53493, 53506, 53510, 53535, 53539, 53570, 53593, 53599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints273
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (53409, true, 877969, 4, 188763335),
   (53421, true, 141267, 1, 49153104),
   (53430, true, 31641870, 7, 177378715800),
   (53445, true, 54411339045, 673, 11366905130015400),
   (53454, true, 273612, 1, 140362956),
   (53490, false, 561690, 7, 1918704600),
   (53493, true, 154412947293, 1601, 27906102220120740),
   (53506, true, 179056, 1, 72305640),
   (53510, false, 7539393119, 1020, 4789431980171279),
   (53535, true, 413340, 1, 263504250),
   (53539, true, 2677357, 7, 874988136),
   (53570, false, 2035220, 23, 40323673500),
   (53593, true, 160744249873968289, 26605, 64447067016514693688913288),
   (53599, true, 173046433, 6, 2276234370487)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints273

#print axioms CongruentPoints273.on_curve
#print axioms CongruentPoints273.indep
#print axioms CongruentPoints273.count
