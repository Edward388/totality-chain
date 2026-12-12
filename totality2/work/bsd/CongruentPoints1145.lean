/-
  bsd/CongruentPoints1145.lean — T39 goal G899: points for congruent curves in 227801–228000 with Tunnell A = 2B
  (n = 227815, 227830, 227831, 227833, 227857, 227874, 227895, 227905, 227919, 227929, 227931, 227953, 227958, 227959), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1145
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (227815, true, 11136209, 4, 35115515673),
   (227830, false, 7963220, 7, 22078626900),
   (227831, true, 132475058667961, 5895, 1522033375846843268416),
   (227833, false, 38617, 1, 44124120),
   (227857, true, 114539384617, 366, 37362594596736115),
   (227874, true, 478242, 1, 290771136),
   (227895, false, 159201, 1, 65064132),
   (227905, false, 209855, 1, 40720800),
   (227919, true, 378012, 1, 185414886),
   (227929, true, 66905512921, 207, 17120471574279320),
   (227931, true, 26257275, 1, 134542073160),
   (227953, true, 1088153, 1, 1109916060),
   (227958, false, 6646658, 107, 6728568088040),
   (227959, true, 426409, 1, 235315080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints1145

#print axioms CongruentPoints1145.on_curve
#print axioms CongruentPoints1145.indep
#print axioms CongruentPoints1145.count
