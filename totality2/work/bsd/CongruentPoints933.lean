/-
  bsd/CongruentPoints933.lean — T39 goal G878: points for congruent curves in 185401–185600 with Tunnell A = 2B
  (n = 185421, 185426, 185430, 185479, 185497, 185518, 185521, 185523, 185542, 185565, 185566, 185574), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints933
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (185421, false, 12996, 1, 21086010),
   (185426, false, 3373847, 6, 10579934933),
   (185430, true, 54578230, 17, 76409522000),
   (185479, true, 8965000093921, 5076, 22710723343015302575),
   (185497, true, 39717847, 7, 243667505640),
   (185518, true, 1142215875025, 1026, 1202762596366528505),
   (185521, false, 37553, 1, 35207136),
   (185523, false, 4376775, 94, 3429485952165),
   (185542, true, 12113242, 1, 42154082160),
   (185565, true, 587275, 1, 426994100),
   (185566, true, 297942121, 40, 428605664331),
   (185574, true, 117104877, 23, 690922875249)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints933

#print axioms CongruentPoints933.on_curve
#print axioms CongruentPoints933.indep
#print axioms CongruentPoints933.count
