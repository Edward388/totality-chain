/-
  bsd/CongruentPoints427.lean — T39 goal G647: points for congruent curves in 84201–84400 with Tunnell A = 2B
  (n = 84245, 84254, 84255, 84279, 84315, 84323, 84326, 84334, 84346, 84349, 84351, 84354, 84390, 84391, 84395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints427
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (84245, true, 126842110201, 230, 45146799199055301),
   (84254, true, 1230458016073225, 5268, 43161786855783164402405),
   (84255, true, 207390097092025, 8106, 2985569803407001573925),
   (84279, true, 2088763203534121, 17600, 95455265270378698218581),
   (84315, true, 11015235, 1, 36557621100),
   (84323, true, 20968973, 7, 94138354080),
   (84326, false, 4327682, 9, 10993324328),
   (84334, false, 198425684, 51, 1317121835140),
   (84346, true, 99294219850, 363, 31091965933052080),
   (84349, true, 116411779560807025, 727122, 36688678969353222831954335),
   (84351, false, 16474671, 14, 5622066225),
   (84354, false, 14323314162, 1781, 31976588071993248),
   (84390, false, 63504, 1, 14005656),
   (84391, true, 106133259961, 673, 32256039119301480),
   (84395, true, 66234938095225, 2698, 539028863567984545275)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints427

#print axioms CongruentPoints427.on_curve
#print axioms CongruentPoints427.indep
#print axioms CongruentPoints427.count
