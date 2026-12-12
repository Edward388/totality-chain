/-
  bsd/CongruentPoints634.lean — T39 goal G821: points for congruent curves in 125601–125800 with Tunnell A = 2B
  (n = 125617, 125630, 125643, 125665, 125671, 125690, 125697, 125741, 125749, 125751, 125769, 125773, 125795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints634
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (125617, true, 8758089523162225, 214704, 614903898804731058635785),
   (125630, false, 314330, 3, 608923000),
   (125643, false, 544887, 22, 44886882915),
   (125665, false, 10496, 1, 12829392),
   (125671, false, 2683044, 5, 2677528854),
   (125690, true, 176890, 1, 52348800),
   (125697, true, 1887600, 1, 2587616460),
   (125741, true, 463772, 1, 304002546),
   (125749, true, 320437, 1, 166839504),
   (125751, false, 5471087, 24, 168938370503),
   (125769, true, 2379223, 3, 3227956732),
   (125773, true, 6270525, 7, 2897009520),
   (125795, true, 169561722195, 1063, 38067006804283800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints634

#print axioms CongruentPoints634.on_curve
#print axioms CongruentPoints634.indep
#print axioms CongruentPoints634.count
