/-
  bsd/CongruentPoints110.lean — T39 goal G169: points for congruent curves in 20801–21000 with Tunnell A = 2B
  (n = 20805, 20810, 20815, 20831, 20845, 20890, 20909, 20910, 20922, 20930, 20935, 20945, 20958, 20962, 20967, 20989, 20991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints110
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (20805, false, 444771, 7, 611760708),
   (20810, true, 14774190760658641, 29930, 1795788589120808324626311),
   (20815, false, 233289, 5, 224668416),
   (20831, true, 40016267676, 823, 7490782720235430),
   (20845, true, 11730625, 22, 20498573625),
   (20890, false, 189834490, 161, 6987165790800),
   (20909, true, 94192, 1, 28186956),
   (20910, true, 8573100, 7, 24922001700),
   (20922, true, 697686, 5, 385662816),
   (20930, false, 14, 3, 704816),
   (20935, true, 40531621938025, 11997, 257328321041322712900),
   (20945, true, 1640384, 7, 1638970248),
   (20958, true, 705894, 5, 397432728),
   (20962, true, 19460350, 17, 81581550960),
   (20967, true, 42108, 1, 7493310),
   (20989, true, 63707731, 23, 500714534760),
   (20991, false, 636804, 13, 2784904290)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints110

#print axioms CongruentPoints110.on_curve
#print axioms CongruentPoints110.indep
#print axioms CongruentPoints110.count
