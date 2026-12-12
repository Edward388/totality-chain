/-
  bsd/CongruentPoints59.lean — T39 goal G113: points for congruent curves in 11001–11200 with Tunnell A = 2B
  (n = 11005, 11010, 11022, 11029, 11055, 11063, 11065, 11082, 11085, 11102, 11110, 11111, 11127, 11135, 11141, 11165, 11186, 11190, 11193, 11195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints59
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (11005, true, 105625, 2, 31204875),
   (11010, false, 126150, 7, 186301800),
   (11022, true, 3644850, 17, 3382172640),
   (11029, true, 1809025, 2, 2432415015),
   (11055, true, 15895, 1, 1439900),
   (11063, true, 2157961, 5, 3143900916),
   (11065, false, 11025, 1, 98700),
   (11082, true, 176418, 1, 73953000),
   (11085, false, 14026335, 62, 150690921975),
   (11102, true, 1241363647225, 7326, 1213340302888252435),
   (11110, true, 42541301, 25, 273748945701),
   (11111, true, 332880025, 172, 958562068035),
   (11127, false, 1822500, 13, 625437450),
   (11135, true, 1540081, 9, 1549194904),
   (11141, false, 2102500, 17, 3535823550),
   (11165, true, 38115, 1, 7114800),
   (11186, true, 13778, 1, 944208),
   (11190, false, 2024298975, 1906, 1826728817316975),
   (11193, true, 284089, 5, 26136188),
   (11195, true, 22445, 1, 2914500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints59

#print axioms CongruentPoints59.on_curve
#print axioms CongruentPoints59.indep
#print axioms CongruentPoints59.count
