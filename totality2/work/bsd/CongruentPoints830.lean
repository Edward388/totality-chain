/-
  bsd/CongruentPoints830.lean — T39 goal G859: points for congruent curves in 164801–165000 with Tunnell A = 2B
  (n = 164829, 164833, 164859, 164869, 164886, 164903, 164905, 164910, 164917, 164931, 164957, 164958, 164985, 164990, 164994), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints830
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (164829, true, 193029, 1, 44135820),
   (164833, true, 390625, 1, 221340000),
   (164859, true, 282747, 1, 122146704),
   (164869, false, 152100, 1, 24811410),
   (164886, false, 98283, 1, 41505291),
   (164903, true, 653680335025, 507, 527391489628562480),
   (164905, true, 92181895, 21, 543873180500),
   (164910, true, 26275660, 11, 87629326100),
   (164917, false, 3833764, 5, 2969947266),
   (164931, false, 33813, 1, 29683836),
   (164957, true, 705757, 1, 576479280),
   (164958, true, 12562854, 5, 42060435192),
   (164985, false, 88935, 1, 41441400),
   (164990, true, 3774284413392025, 127248, 163793294178003283505725),
   (164994, true, 206082, 1, 56054304)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints830

#print axioms CongruentPoints830.on_curve
#print axioms CongruentPoints830.indep
#print axioms CongruentPoints830.count
