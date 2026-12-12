/-
  bsd/CongruentPoints170.lean — T39 goal G232: points for congruent curves in 32801–33000 with Tunnell A = 2B
  (n = 32809, 32819, 32857, 32858, 32861, 32863, 32870, 32882, 32883, 32893, 32929, 32935, 32953, 32966, 32970), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints170
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (32809, true, 16762056034201, 21750, 25917663917164864949),
   (32819, true, 1940317, 7, 1512328824),
   (32857, true, 2770288, 3, 4584573260),
   (32858, false, 11630647, 46, 233773703835),
   (32861, false, 568516, 5, 447149898),
   (32863, false, 13924, 5, 96931926),
   (32870, true, 3502080, 1, 6553449600),
   (32882, true, 2894418, 7, 4090777440),
   (32883, true, 993825625, 132, 25599654597725),
   (32893, true, 451612, 3, 229193090),
   (32929, true, 377417, 1, 230979204),
   (32935, true, 13227514411225, 14257, 41491964122922542200),
   (32953, true, 574321225, 89, 12259990351560),
   (32966, false, 197549999, 420, 81686936236249),
   (32970, true, 255150, 1, 127801800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints170

#print axioms CongruentPoints170.on_curve
#print axioms CongruentPoints170.indep
#print axioms CongruentPoints170.count
