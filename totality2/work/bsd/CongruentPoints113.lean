/-
  bsd/CongruentPoints113.lean — T39 goal G172: points for congruent curves in 21401–21600 with Tunnell A = 2B
  (n = 21406, 21414, 21431, 21437, 21455, 21459, 21471, 21479, 21494, 21495, 21507, 21513, 21534, 21553, 21574, 21583, 21585, 21590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints113
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (21406, true, 22253, 1, 907137),
   (21414, false, 21218, 1, 421064),
   (21431, true, 7460131100, 149, 643035015543270),
   (21437, false, 174724, 5, 211776774),
   (21455, true, 375769, 1, 229970628),
   (21459, true, 166843725, 1, 2155087027080),
   (21471, true, 28444802271, 301, 4786151097338820),
   (21479, true, 28067306089, 71, 4702165001908920),
   (21494, true, 41999276, 35, 212054344524),
   (21495, false, 378225, 157, 325845523800),
   (21507, false, 104612915600, 3509, 78685791386962780),
   (21513, true, 255025, 1, 128328580),
   (21534, false, 3505683, 13, 1829061729),
   (21553, true, 3617699100625, 12719, 1834957656425961600),
   (21574, false, 86247, 2, 853923),
   (21583, true, 409050625, 137, 1148279714400),
   (21585, true, 21660, 1, 265050),
   (21590, false, 20076660, 113, 1231971192900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints113

#print axioms CongruentPoints113.on_curve
#print axioms CongruentPoints113.indep
#print axioms CongruentPoints113.count
