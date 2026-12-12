/-
  bsd/CongruentPoints944.lean — T39 goal G879: points for congruent curves in 187601–187800 with Tunnell A = 2B
  (n = 187629, 187635, 187643, 187678, 187701, 187710, 187726, 187746, 187761), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints944
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (187629, true, 12253617, 8, 8540771049),
   (187635, false, 11854815, 16, 160271031375),
   (187643, true, 10359723819196675225, 7367146, 6110386597273406383690704885),
   (187678, false, 849366, 5, 4252708152),
   (187701, true, 2827096659, 5, 150317791980048),
   (187710, true, 25038960, 1, 125288793000),
   (187726, false, 204687, 4, 1355747337),
   (187746, false, 341172, 7, 5369756652),
   (187761, false, 748503, 2, 53404659)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints944

#print axioms CongruentPoints944.on_curve
#print axioms CongruentPoints944.indep
#print axioms CongruentPoints944.count
