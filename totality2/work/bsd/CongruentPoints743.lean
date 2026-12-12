/-
  bsd/CongruentPoints743.lean — T39 goal G845: points for congruent curves in 147401–147600 with Tunnell A = 2B
  (n = 147435, 147478, 147495, 147559, 147565, 147570, 147574, 147585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints743
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (147435, false, 44100, 1, 29543850),
   (147478, true, 218529076687441, 37370, 1079977395774716226489),
   (147495, true, 20548206858169, 7345, 85877759744256094928),
   (147559, true, 1136767374792361, 30861, 38033208758024476256260),
   (147565, false, 41130403415, 1342, 53248254496511475),
   (147570, true, 63336270, 7, 500760176400),
   (147574, false, 49668694, 41, 1712910720480),
   (147585, true, 66536730570025, 14911, 472148619810339168100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints743

#print axioms CongruentPoints743.on_curve
#print axioms CongruentPoints743.indep
#print axioms CongruentPoints743.count
