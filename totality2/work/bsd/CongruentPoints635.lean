/-
  bsd/CongruentPoints635.lean — T39 goal G821: points for congruent curves in 125801–126000 with Tunnell A = 2B
  (n = 125859, 125885, 125895, 125922, 125965, 125983, 125990, 125994), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints635
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (125859, false, 111747, 1, 19357128),
   (125885, true, 17373612481, 368, 441377405916321),
   (125895, true, 150948105, 4, 1854397469925),
   (125922, true, 144150, 1, 26638920),
   (125965, false, 10005525, 13, 59436277200),
   (125983, true, 42088904572, 303, 8302336073613010),
   (125990, true, 12801390336, 251, 1136353233155616),
   (125994, false, 1679046, 5, 3453286608)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints635

#print axioms CongruentPoints635.on_curve
#print axioms CongruentPoints635.indep
#print axioms CongruentPoints635.count
