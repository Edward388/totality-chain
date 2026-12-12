/-
  bsd/CongruentPoints454.lean — T39 goal G691: points for congruent curves in 89601–89800 with Tunnell A = 2B
  (n = 89609, 89635, 89654, 89655, 89674, 89693, 89726, 89727, 89746, 89754, 89759), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints454
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (89609, true, 420473, 2, 142540347),
   (89635, false, 12740, 27, 7375472650),
   (89654, true, 65689150, 21, 425167224040),
   (89655, true, 390225, 2, 96101775),
   (89674, false, 781456, 5, 1857497928),
   (89693, true, 178329473, 44, 542210441535),
   (89726, true, 26250133, 17, 20913855963),
   (89727, false, 4324452, 7, 1649802330),
   (89746, true, 376832, 1, 224668416),
   (89754, true, 146202, 1, 44128224),
   (89759, true, 68397417841, 599, 15780853328693040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints454

#print axioms CongruentPoints454.on_curve
#print axioms CongruentPoints454.indep
#print axioms CongruentPoints454.count
