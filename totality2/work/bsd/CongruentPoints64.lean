/-
  bsd/CongruentPoints64.lean — T39 goal G118: points for congruent curves in 12001–12200 with Tunnell A = 2B
  (n = 12030, 12035, 12039, 12045, 12070, 12095, 12110, 12117, 12121, 12135, 12155, 12161, 12166, 12173, 12185, 12189, 12190, 12199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints64
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (12030, true, 7236045, 11, 19066978575),
   (12035, true, 2036525, 13, 147090900),
   (12039, false, 11025, 1, 507780),
   (12045, false, 16216695, 62, 174643501725),
   (12070, false, 257346, 7, 270136392),
   (12095, true, 124025, 2, 40217925),
   (12110, true, 748225, 6, 526002175),
   (12117, false, 9969987, 31, 18995696460),
   (12121, true, 139129, 1, 51697800),
   (12135, true, 2492505625, 453, 5338099821500),
   (12155, true, 48841, 2, 1025661),
   (12161, true, 32500196788924528225, 6904072, 185250716586762072500793635055),
   (12166, true, 19602, 1, 2151864),
   (12173, true, 1107373, 1, 1165238040),
   (12185, true, 50760851362225, 5031, 361647385661337262300),
   (12189, true, 9473811, 7, 29101964760),
   (12190, true, 204114461620381225, 1778808, 90555482468538867570476075),
   (12199, true, 1229881, 10, 173413221)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints64

#print axioms CongruentPoints64.on_curve
#print axioms CongruentPoints64.indep
#print axioms CongruentPoints64.count
