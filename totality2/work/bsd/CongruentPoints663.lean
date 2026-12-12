/-
  bsd/CongruentPoints663.lean — T39 goal G836: points for congruent curves in 131401–131600 with Tunnell A = 2B
  (n = 131405, 131415, 131439, 131446, 131461, 131469, 131493, 131502, 131537, 131547, 131573), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints663
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (131405, true, 2088025, 2, 2920034325),
   (131415, false, 123201, 1, 16051932),
   (131439, true, 323761, 1, 168355720),
   (131446, false, 18657378, 13, 52080916824),
   (131461, true, 183143907, 37, 459417341976),
   (131469, true, 623650729, 46, 13939127840755),
   (131493, false, 8957, 1, 12415780),
   (131502, true, 8324218, 3, 23772818440),
   (131537, false, 145302500, 81, 10254395553850),
   (131547, false, 83984043, 109, 14302251412020),
   (131573, true, 131309985573, 301, 47385951476598540)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints663

#print axioms CongruentPoints663.on_curve
#print axioms CongruentPoints663.indep
#print axioms CongruentPoints663.count
