/-
  bsd/CongruentPoints397.lean — T39 goal G605: points for congruent curves in 78201–78400 with Tunnell A = 2B
  (n = 78229, 78245, 78279, 78329, 78385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints397
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (78229, true, 172229021373474025, 415002, 71256840498005627914746515),
   (78245, true, 205953500041, 1092, 83324233834053211),
   (78279, true, 10428719775, 173, 1037770647791760),
   (78329, false, 976144, 5, 1677212004),
   (78385, true, 16114017481, 114, 2041437941914429)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints397

#print axioms CongruentPoints397.on_curve
#print axioms CongruentPoints397.indep
#print axioms CongruentPoints397.count
