/-
  bsd/CongruentPoints903.lean — T39 goal G875: points for congruent curves in 179401–179600 with Tunnell A = 2B
  (n = 179405, 179410, 179423, 179439, 179446, 179457, 179511, 179529, 179565, 179582, 179598), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints903
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (179405, true, 28986882501069025, 360598, 2929354868904119197470825),
   (179410, false, 42350, 9, 2990587600),
   (179423, true, 2096180974196761, 107640, 12311643298610565264259),
   (179439, true, 72369129, 20, 78685920117),
   (179446, true, 364434334, 45, 529284511448),
   (179457, true, 395413225, 19, 7756543222640),
   (179511, true, 493341536731849, 48475, 5682538737113625805132),
   (179529, true, 34768783, 9, 186221601748),
   (179565, false, 491415, 2, 367217325),
   (179582, false, 234650, 3, 774621640),
   (179598, true, 2175600, 1, 3198038760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints903

#print axioms CongruentPoints903.on_curve
#print axioms CongruentPoints903.indep
#print axioms CongruentPoints903.count
