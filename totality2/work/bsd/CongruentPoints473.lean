/-
  bsd/CongruentPoints473.lean — T39 goal G715: points for congruent curves in 93401–93600 with Tunnell A = 2B
  (n = 93415, 93439, 93478, 93522, 93535, 93538, 93539, 93545, 93551, 93566, 93574, 93595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints473
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (93415, true, 4426972893321001, 141154, 267253029917911987070451),
   (93439, false, 66564, 1, 16918350),
   (93478, true, 96250, 1, 7114800),
   (93522, true, 142572, 1, 40633020),
   (93535, true, 138020602679089, 25075, 1466928184137517393812),
   (93538, true, 937898971739820330529, 9841300, 28721943871212319388008872821583),
   (93539, true, 2792113895968849, 24820, 147505151649843668283993),
   (93545, true, 6372378945, 92, 504747224669025),
   (93551, true, 4118687329, 73, 262381524044640),
   (93566, false, 8105878, 461, 56613487582344),
   (93574, true, 179495986150, 503, 75382609709840160),
   (93595, true, 108045, 1, 17742900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints473

#print axioms CongruentPoints473.on_curve
#print axioms CongruentPoints473.indep
#print axioms CongruentPoints473.count
