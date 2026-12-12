/-
  bsd/CongruentPoints591.lean — T39 goal G797: points for congruent curves in 117001–117200 with Tunnell A = 2B
  (n = 117005, 117015, 117021, 117047, 117059, 117065, 117079, 117102, 117130, 117151, 117165), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints591
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (117005, false, 1805, 1, 4970400),
   (117015, true, 3391252913836225, 114023, 176500574743873908774700),
   (117021, true, 104093413559441881, 462642, 32597470976678303630787755),
   (117047, true, 3114223, 3, 5171757920),
   (117059, false, 283024, 5, 1549586724),
   (117065, true, 2316012204025, 3404, 2856830092894780275),
   (117079, true, 380478015241, 161, 234682407909682200),
   (117102, false, 781926, 5, 2494686168),
   (117130, true, 474721, 2, 52694031),
   (117151, true, 175284337, 23, 2170791858144),
   (117165, true, 62683275, 7, 494194940100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints591

#print axioms CongruentPoints591.on_curve
#print axioms CongruentPoints591.indep
#print axioms CongruentPoints591.count
