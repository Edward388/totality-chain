/-
  bsd/CongruentPoints506.lean — T39 goal G767: points for congruent curves in 100001–100200 with Tunnell A = 2B
  (n = 100014, 100030, 100037, 100045, 100054, 100135, 100137, 100149, 100166, 100182, 100191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints506
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (100014, true, 7212402, 1, 19367703504),
   (100030, true, 129605, 1, 29668275),
   (100037, true, 745093153, 12, 20334555177265),
   (100045, false, 41342895, 98, 6172279402575),
   (100054, false, 4275, 1, 6535905),
   (100135, false, 8281, 1, 9081072),
   (100137, true, 121755543, 31, 823063353840),
   (100149, true, 189525, 1, 70048440),
   (100166, true, 1429642, 3, 1326707776),
   (100182, true, 961068, 1, 937041300),
   (100191, true, 36770097, 19, 40152945924)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints506

#print axioms CongruentPoints506.on_curve
#print axioms CongruentPoints506.indep
#print axioms CongruentPoints506.count
