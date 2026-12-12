/-
  bsd/CongruentPoints401.lean — T39 goal G611: points for congruent curves in 79001–79200 with Tunnell A = 2B
  (n = 79009, 79030, 79035, 79055, 79118, 79169, 79177), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints401
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (79009, true, 183250369, 47, 756095598000),
   (79030, true, 875985555481, 1260, 811417377670442621),
   (79035, true, 86640, 1, 10448100),
   (79055, true, 37587750883225, 10143, 224986760789591944900),
   (79118, false, 1899011, 5, 762351513),
   (79169, false, 2128137232, 521, 986484662665788),
   (79177, true, 66015625, 17, 503125155000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints401

#print axioms CongruentPoints401.on_curve
#print axioms CongruentPoints401.indep
#print axioms CongruentPoints401.count
