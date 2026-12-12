/-
  bsd/CongruentPoints298.lean — T39 goal G372: points for congruent curves in 58401–58600 with Tunnell A = 2B
  (n = 58406, 58422, 58458, 58466, 58479, 58485, 58487, 58533, 58542, 58546, 58551, 58558, 58559, 58562, 58565, 58595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints298
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (58406, true, 143321433286249, 32214, 1554819176599138701035),
   (58422, true, 99372, 1, 25339860),
   (58458, true, 112908, 1, 32458140),
   (58466, true, 353648, 1, 207414552),
   (58479, true, 5182416121, 224, 307517417273485),
   (58485, false, 212415, 4, 420019425),
   (58487, false, 20449, 5, 209070576),
   (58533, true, 3950977500, 193, 207108475780050),
   (58542, true, 80850, 1, 15855840),
   (58546, true, 95922, 1, 23532864),
   (58551, false, 689127, 7, 2311935912),
   (58558, true, 3241058, 1, 5833904400),
   (58559, true, 1814845201, 119, 68771274839280),
   (58562, true, 87362, 1, 19161120),
   (58565, false, 484, 1, 1288386),
   (58595, true, 80645, 1, 15735300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints298

#print axioms CongruentPoints298.on_curve
#print axioms CongruentPoints298.indep
#print axioms CongruentPoints298.count
