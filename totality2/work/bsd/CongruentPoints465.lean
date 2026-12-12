/-
  bsd/CongruentPoints465.lean — T39 goal G707: points for congruent curves in 91801–92000 with Tunnell A = 2B
  (n = 91805, 91806, 91830, 91846, 91851, 91869, 91877, 91905, 91910, 91930, 91931, 91977), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints465
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (91805, true, 301735983025, 536, 165110659204302825),
   (91806, false, 41504034, 25, 255245726736),
   (91830, true, 11658645, 11, 12052725525),
   (91846, false, 38475, 1, 16358715),
   (91851, true, 461009766529, 2120, 139337048235279167),
   (91869, false, 381741572, 67, 3048654448378),
   (91877, true, 38049244, 15, 197041738222),
   (91905, true, 310249, 1, 165052468),
   (91910, true, 714025, 2, 517228725),
   (91930, true, 14570905, 12, 23240593475),
   (91931, true, 52492601, 2, 380308894245),
   (91977, true, 404600889, 50, 6696360149787)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints465

#print axioms CongruentPoints465.on_curve
#print axioms CongruentPoints465.indep
#print axioms CongruentPoints465.count
