/-
  bsd/CongruentPoints884.lean — T39 goal G873: points for congruent curves in 175601–175800 with Tunnell A = 2B
  (n = 175630, 175638, 175674, 175682, 175683, 175685, 175690, 175695, 175719, 175726, 175729, 175745, 175746), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints884
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (175630, false, 3136, 1, 9833712),
   (175638, true, 12092377, 2, 41979117565),
   (175674, false, 3505683, 7, 14720064561),
   (175682, true, 395589497, 14, 7838186916435),
   (175683, true, 4136199949131570961, 173940, 8412051615451591403222585209),
   (175685, true, 7141007985115225, 27838, 603337516161629020850325),
   (175690, true, 706353265970752009, 916368, 580560082449109607369081573),
   (175695, true, 811801, 2, 366122251),
   (175719, false, 4356, 1, 11593890),
   (175726, true, 2209202, 1, 3273217584),
   (175729, true, 4199153, 1, 8597296848),
   (175745, true, 3848711582860225, 25568, 238659906433860663546975),
   (175746, false, 167042, 1, 22324672)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints884

#print axioms CongruentPoints884.on_curve
#print axioms CongruentPoints884.indep
#print axioms CongruentPoints884.count
