/-
  bsd/CongruentPoints787.lean — T39 goal G855: points for congruent curves in 156201–156400 with Tunnell A = 2B
  (n = 156210, 156221, 156239, 156247, 156309, 156323, 156369, 156370, 156374, 156377, 156385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints787
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (156210, true, 161290, 1, 16129000),
   (156221, true, 59183725, 9, 444777530120),
   (156239, false, 3887, 1, 9737832),
   (156247, true, 32357174161, 435, 2364924924019216),
   (156309, true, 157323, 1, 7073352),
   (156323, true, 179308890243, 179, 75898506613841100),
   (156369, true, 1229881, 1, 1352869100),
   (156370, false, 873620, 3, 1031268700),
   (156374, true, 42784854025, 412, 6940824998404635),
   (156377, true, 25260992, 11, 84115126200),
   (156385, false, 2030625, 13, 37550089500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints787

#print axioms CongruentPoints787.on_curve
#print axioms CongruentPoints787.indep
#print axioms CongruentPoints787.count
