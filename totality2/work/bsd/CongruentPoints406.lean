/-
  bsd/CongruentPoints406.lean — T39 goal G619: points for congruent curves in 80001–80200 with Tunnell A = 2B
  (n = 80015, 80030, 80065, 80085, 80094, 80121, 80166, 80178, 80179, 80189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints406
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (80015, true, 491985, 2, 262080975),
   (80030, true, 2416906, 3, 3586688504),
   (80065, false, 623365775, 93, 7529478872300),
   (80085, true, 22824225, 2, 109031322825),
   (80094, false, 28322, 1, 12608288),
   (80121, false, 377417, 9, 3980214352),
   (80166, false, 215433012, 137, 21856952698308),
   (80178, true, 2025366, 5, 413174664),
   (80179, true, 1435933, 3, 1487626588),
   (80189, true, 429777, 2, 187526031)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints406

#print axioms CongruentPoints406.on_curve
#print axioms CongruentPoints406.indep
#print axioms CongruentPoints406.count
