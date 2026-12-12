/-
  bsd/CongruentPoints567.lean — T39 goal G784: points for congruent curves in 112201–112400 with Tunnell A = 2B
  (n = 112201, 112255, 112286, 112290, 112299, 112306, 112326, 112353, 112359, 112399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints567
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (112201, true, 133225, 1, 26218680),
   (112255, true, 9117385225, 237, 628828876730600),
   (112286, true, 9516893152339225, 16994, 928410982017858469412445),
   (112290, true, 549100, 1, 398291300),
   (112299, true, 122539857, 32, 468652379481),
   (112306, true, 13083649, 2, 47297391135),
   (112326, true, 169362, 1, 52163496),
   (112353, true, 34392815209, 515, 3184697283238448),
   (112359, true, 545025, 1, 393726060),
   (112399, true, 6317229361, 31, 502026304469040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints567

#print axioms CongruentPoints567.on_curve
#print axioms CongruentPoints567.indep
#print axioms CongruentPoints567.count
