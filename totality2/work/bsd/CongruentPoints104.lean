/-
  bsd/CongruentPoints104.lean — T39 goal G162: points for congruent curves in 19601–19800 with Tunnell A = 2B
  (n = 19610, 19619, 19623, 19637, 19642, 19645, 19646, 19662, 19669, 19670, 19671, 19686, 19695, 19711, 19714, 19721, 19726, 19734, 19741, 19758, 19762, 19765, 19778), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints104
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (19610, true, 28090, 1, 3370800),
   (19619, true, 727609, 6, 149159845),
   (19623, true, 5520604, 15, 7786811942),
   (19637, true, 495730225, 72, 10802210280535),
   (19642, true, 599886, 5, 266882616),
   (19645, true, 27925993095025, 26358, 128749715879506985825),
   (19646, true, 87362, 1, 25160256),
   (19662, true, 37439232, 31, 197766465120),
   (19669, true, 1338649, 2, 1546139595),
   (19670, true, 4437566, 13, 6192509064),
   (19671, true, 544231, 5, 171976996),
   (19686, false, 10082, 1, 1697752),
   (19695, true, 1723969, 7, 1875678272),
   (19711, false, 4761, 5, 33999888),
   (19714, false, 1731856, 89, 205486806840),
   (19721, true, 34225, 1, 5174820),
   (19726, true, 1985281, 10, 315659679),
   (19734, true, 19941, 1, 404685),
   (19741, true, 269059, 1, 139187160),
   (19758, true, 44400, 1, 8378280),
   (19762, true, 2381321, 10, 2050317381),
   (19765, true, 119475, 1, 40727700),
   (19778, true, 53564218, 9, 391848172840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 23 := rfl

end CongruentPoints104

#print axioms CongruentPoints104.on_curve
#print axioms CongruentPoints104.indep
#print axioms CongruentPoints104.count
