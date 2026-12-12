/-
  bsd/CongruentPoints641.lean — T39 goal G831: points for congruent curves in 127001–127200 with Tunnell A = 2B
  (n = 127010, 127015, 127018, 127029, 127049, 127065, 127087, 127091, 127094, 127095, 127097, 127099, 127127, 127131, 127145, 127158, 127169, 127185, 127190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints641
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (127010, true, 62044385, 14, 447650237775),
   (127015, true, 56523776, 13, 393122758176),
   (127018, true, 74611841, 20, 471972216639),
   (127029, false, 21, 1, 582120),
   (127049, false, 33124, 1, 22323210),
   (127065, false, 1359015, 62, 569403016875),
   (127087, true, 17332512409, 340, 1210799323114173),
   (127091, false, 636291, 7, 4941512400),
   (127094, false, 4457882, 43, 496075852272),
   (127095, true, 106159989739609, 17974, 1008682444649783193173),
   (127097, true, 79522178057, 62, 22424574101410845),
   (127099, true, 2011072, 3, 2345664104),
   (127127, false, 785780996, 95, 23434540871742),
   (127131, true, 460452796, 55, 5433693171094),
   (127145, true, 2271952225, 38, 107938430882025),
   (127158, false, 150, 1, 1557360),
   (127169, false, 3459463, 22, 114299382981),
   (127185, false, 6753615, 53, 928278242100),
   (127190, true, 2412286, 3, 3297942584)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints641

#print axioms CongruentPoints641.on_curve
#print axioms CongruentPoints641.indep
#print axioms CongruentPoints641.count
