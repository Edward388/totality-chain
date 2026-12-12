/-
  bsd/CongruentPoints550.lean — T39 goal G781: points for congruent curves in 108801–109000 with Tunnell A = 2B
  (n = 108834, 108849, 108854, 108870, 108885, 108894, 108915, 108937, 108965, 108966), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints550
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (108834, true, 3661218, 1, 7002391968),
   (108849, true, 3267379921, 102, 175189788817615),
   (108854, true, 289231146, 7, 4918058902560),
   (108870, true, 110016, 1, 5253264),
   (108885, true, 223260, 1, 92094750),
   (108894, false, 2669334, 5, 873508536),
   (108915, true, 20990207715, 197, 2978762931015300),
   (108937, false, 1895225, 7, 6869776320),
   (108965, true, 64180385, 16, 463061477775),
   (108966, true, 245872, 1, 109290104)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints550

#print axioms CongruentPoints550.on_curve
#print axioms CongruentPoints550.indep
#print axioms CongruentPoints550.count
