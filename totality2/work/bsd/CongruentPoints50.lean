/-
  bsd/CongruentPoints50.lean — T39 goal G104: points for congruent curves in 9201–9400 with Tunnell A = 2B
  (n = 9214, 9215, 9222, 9226, 9230, 9255, 9271, 9281, 9303, 9339, 9345, 9347, 9354, 9366, 9367, 9374, 9377, 9379, 9390, 9395, 9399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints50
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (9214, true, 55509233, 76, 117542475063),
   (9215, true, 34432884721, 73, 6389394023923944),
   (9222, false, 7056, 5, 19357128),
   (9226, false, 1973727, 16, 1822448817),
   (9230, false, 72946250, 131, 1200838119000),
   (9255, true, 1777787555569, 13221, 982960020273955472),
   (9271, true, 14848273, 36, 33616062073),
   (9281, true, 363928660225, 2528, 216609985835064705),
   (9303, true, 1373743, 9, 1346268140),
   (9339, true, 2642937, 16, 1831555341),
   (9345, true, 198025, 2, 86536925),
   (9347, true, 14524237, 23, 52046510880),
   (9354, true, 11532, 1, 724284),
   (9366, true, 14620326, 19, 54387612720),
   (9367, true, 243049, 5, 32082468),
   (9374, true, 2043532, 13, 1845309396),
   (9377, true, 371496345025, 2576, 223230113353289055),
   (9379, true, 26683587, 1, 137837151144),
   (9390, false, 5868726, 25, 40659768),
   (9395, true, 139445, 1, 51953700),
   (9399, false, 213444, 13, 727199550)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints50

#print axioms CongruentPoints50.on_curve
#print axioms CongruentPoints50.indep
#print axioms CongruentPoints50.count
