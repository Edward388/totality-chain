/-
  bsd/CongruentPoints819.lean — T39 goal G858: points for congruent curves in 162601–162800 with Tunnell A = 2B
  (n = 162609, 162610, 162626, 162635, 162669, 162682, 162690, 162714, 162715, 162719, 162781), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints819
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (162609, false, 823296, 5, 3612172608),
   (162610, false, 13528046, 15, 125033054608),
   (162626, false, 269125046, 123, 40120233840280),
   (162635, true, 2371116356859991225, 2612904, 3226075689226189973189898925),
   (162669, true, 157900963198225, 22302, 1703895197079351867695),
   (162682, true, 391226487615810025, 81548, 244703801059230354627952395),
   (162690, true, 171394, 1, 22324672),
   (162714, true, 5892486, 1, 14298227280),
   (162715, true, 204474340315, 561, 89514240436766600),
   (162719, true, 1289242008553972489, 1314237, 1428660235579632955164153800),
   (162781, false, 1076900, 3, 1030759730)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints819

#print axioms CongruentPoints819.on_curve
#print axioms CongruentPoints819.indep
#print axioms CongruentPoints819.count
