/-
  bsd/CongruentPoints443.lean — T39 goal G668: points for congruent curves in 87401–87600 with Tunnell A = 2B
  (n = 87406, 87409, 87411, 87419, 87429, 87431, 87438, 87447, 87454, 87470, 87477, 87527, 87531, 87535, 87583, 87591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints443
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (87406, false, 87318, 1, 1158696),
   (87409, false, 75504905647, 5279, 669018805787601912),
   (87411, false, 24336, 1, 13096980),
   (87419, true, 347643, 1, 198388272),
   (87429, true, 76845073, 12, 664531956487),
   (87431, true, 2405412025, 33, 117880977399040),
   (87438, false, 77736087, 32, 391717130805),
   (87447, true, 13647088, 11, 31839518620),
   (87454, true, 4434242, 7, 2400172704),
   (87470, false, 640820, 3, 366037100),
   (87477, true, 183027, 1, 68779620),
   (87527, true, 297025, 1, 154690620),
   (87531, true, 5222683, 7, 6810378632),
   (87535, true, 214119013360, 1523, 31457885591737500),
   (87583, true, 26812425025, 463, 3134348355304320),
   (87591, false, 24861009, 175, 13374461494836)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints443

#print axioms CongruentPoints443.on_curve
#print axioms CongruentPoints443.indep
#print axioms CongruentPoints443.count
