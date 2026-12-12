/-
  bsd/CongruentPoints726.lean — T39 goal G844: points for congruent curves in 144001–144200 with Tunnell A = 2B
  (n = 144003, 144006, 144007, 144015, 144030, 144079, 144102, 144105, 144118, 144129, 144142, 144155, 144159, 144194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints726
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (144003, true, 847872, 1, 769377600),
   (144006, false, 10443, 1, 14677371),
   (144007, true, 2207413658900641, 69630, 98386733989276599504311),
   (144015, false, 219615, 2, 249571575),
   (144030, true, 11016150, 1, 36560122200),
   (144079, true, 199001270181961, 37145, 128356103220446081916),
   (144102, false, 382689506, 65, 9263267304472),
   (144105, true, 471900, 1, 308686950),
   (144118, true, 1465100, 1, 1764775740),
   (144129, true, 1133335761, 71, 29282187258360),
   (144142, true, 208658, 1, 68915280),
   (144155, true, 216237025, 38, 860957383575),
   (144159, true, 194574601, 33, 1603448430220),
   (144194, false, 82944, 1, 33969600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints726

#print axioms CongruentPoints726.on_curve
#print axioms CongruentPoints726.indep
#print axioms CongruentPoints726.count
