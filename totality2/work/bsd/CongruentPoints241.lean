/-
  bsd/CongruentPoints241.lean — T39 goal G311: points for congruent curves in 47001–47200 with Tunnell A = 2B
  (n = 47003, 47005, 47009, 47010, 47019, 47023, 47026, 47027, 47031, 47066, 47090, 47094, 47143, 47153, 47154, 47158, 47177), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints241
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (47003, false, 6875, 31, 3745288800),
   (47005, true, 7921116, 11, 15516575886),
   (47009, true, 2627641, 7, 2049559980),
   (47010, false, 453690, 19, 11426725800),
   (47019, false, 2061723, 7, 1476502056),
   (47023, true, 28462269532, 697, 2864273605190730),
   (47026, true, 6852402, 7, 16892996016),
   (47027, true, 180474624387, 409, 76596909263562480),
   (47031, true, 7598434561, 390, 223344264571559),
   (47066, true, 537352522, 99, 6388660898704),
   (47090, true, 65219650, 37, 79828851600),
   (47094, true, 80802, 1, 18664056),
   (47143, true, 1804975225, 193, 17736944711640),
   (47153, true, 587269937724409, 32370, 14181240086262786828923),
   (47154, true, 440646, 1, 290826360),
   (47158, true, 260642, 1, 130869720),
   (47177, true, 2614599, 5, 3773156868)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints241

#print axioms CongruentPoints241.on_curve
#print axioms CongruentPoints241.indep
#print axioms CongruentPoints241.count
