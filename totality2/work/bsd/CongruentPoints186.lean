/-
  bsd/CongruentPoints186.lean — T39 goal G250: points for congruent curves in 36001–36200 with Tunnell A = 2B
  (n = 36002, 36005, 36006, 36010, 36022, 36030, 36031, 36051, 36069, 36103, 36110, 36114, 36121, 36134, 36139, 36145, 36146, 36149, 36186, 36190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints186
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (36002, false, 4545887, 12, 5313937265),
   (36005, true, 2903593225, 278, 44693145013725),
   (36006, false, 7426658, 17, 19862883944),
   (36010, true, 37597210, 3, 230524607600),
   (36022, false, 1199350, 23, 20827375920),
   (36030, false, 3174, 1, 2021976),
   (36031, true, 83046769, 7, 756634164000),
   (36051, false, 13725, 11, 511042140),
   (36069, true, 1194649, 2, 1296194165),
   (36103, false, 898704, 5, 79160844),
   (36110, true, 616225, 4, 168229425),
   (36114, true, 39936, 1, 3407040),
   (36121, true, 776161, 3, 620928800),
   (36134, false, 25568098, 31, 118809486984),
   (36139, true, 1370561623083409, 66970, 50383636868756186985327),
   (36145, true, 272853078610225, 86352, 702189903633547357225),
   (36146, true, 50933, 1, 8098347),
   (36149, true, 5521019599225, 9086, 10914189627100851195),
   (36186, true, 318828, 1, 178862508),
   (36190, true, 48510, 1, 7114800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints186

#print axioms CongruentPoints186.on_curve
#print axioms CongruentPoints186.indep
#print axioms CongruentPoints186.count
