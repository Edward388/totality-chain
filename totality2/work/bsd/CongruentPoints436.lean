/-
  bsd/CongruentPoints436.lean — T39 goal G660: points for congruent curves in 86001–86200 with Tunnell A = 2B
  (n = 86001, 86019, 86037, 86071, 86073, 86086, 86095, 86110, 86173, 86195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints436
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (86001, false, 839856047, 204, 100824724552103),
   (86019, true, 124656, 1, 31854060),
   (86037, false, 414239, 20, 22148242991),
   (86071, true, 253348119449569, 9842, 4030335858834054429225),
   (86073, true, 58907199, 25, 184216663332),
   (86086, true, 1137150, 1, 1209145560),
   (86095, true, 197949845386225, 11557, 2780345198157793241100),
   (86110, true, 747915910, 19, 20436367942200),
   (86173, false, 492804, 5, 1472236506),
   (86195, false, 141896984479, 2728, 235647518865674769)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints436

#print axioms CongruentPoints436.on_curve
#print axioms CongruentPoints436.indep
#print axioms CongruentPoints436.count
