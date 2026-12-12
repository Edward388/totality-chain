/-
  bsd/CongruentPoints545.lean — T39 goal G780: points for congruent curves in 107801–108000 with Tunnell A = 2B
  (n = 107814, 107835, 107845, 107855, 107882, 107926, 107929, 107931, 107934, 107954, 107958, 107965, 107966, 107970), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints545
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (107814, true, 117978, 1, 16454592),
   (107835, true, 1965915, 1, 2752281000),
   (107845, true, 297430798356787225, 1444278, 106115101067198532274851275),
   (107855, false, 4356, 1, 7112622),
   (107882, true, 180918, 1, 61774320),
   (107926, true, 306124, 1, 158498340),
   (107929, true, 44623137121, 282, 9250266328803305),
   (107931, true, 201243, 1, 76195728),
   (107934, false, 28227, 1, 17502777),
   (107954, false, 26918647, 22, 232342913733),
   (107958, false, 960304403, 1047, 3667231743943825),
   (107965, false, 53590160, 589, 274192556597700),
   (107966, false, 879194, 3, 387974600),
   (107970, true, 9555345, 8, 20400661575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints545

#print axioms CongruentPoints545.on_curve
#print axioms CongruentPoints545.indep
#print axioms CongruentPoints545.count
