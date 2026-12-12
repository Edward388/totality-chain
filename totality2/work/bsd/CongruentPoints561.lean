/-
  bsd/CongruentPoints561.lean — T39 goal G782: points for congruent curves in 111001–111200 with Tunnell A = 2B
  (n = 111027, 111054, 111098, 111106, 111110, 111111, 111129, 111135, 111137, 111139, 111155, 111162), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints561
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (111027, true, 4932771, 5, 9056567556),
   (111054, true, 596748, 1, 452931732),
   (111098, true, 3097570856430625, 166968, 2576824353340416132175),
   (111106, true, 206286565937, 704, 90293053576966569),
   (111110, true, 1304726641, 74, 41689868159511),
   (111111, true, 213777564, 43, 864195802470),
   (111129, true, 70241161, 25, 87795467216),
   (111135, true, 388864, 1, 232377488),
   (111137, true, 7924283900, 113, 694003745754930),
   (111139, false, 1764, 1, 4667250),
   (111155, false, 996611, 9, 8933051512),
   (111162, true, 4051884, 5, 5935460652)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints561

#print axioms CongruentPoints561.on_curve
#print axioms CongruentPoints561.indep
#print axioms CongruentPoints561.count
