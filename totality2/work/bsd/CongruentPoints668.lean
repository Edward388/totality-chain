/-
  bsd/CongruentPoints668.lean — T39 goal G837: points for congruent curves in 132401–132600 with Tunnell A = 2B
  (n = 132405, 132415, 132465, 132477, 132483, 132485, 132486, 132549, 132553, 132559), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints668
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (132405, true, 1590121, 2, 1890653869),
   (132415, false, 10523975, 9, 6715116100),
   (132465, true, 1759383025, 37, 73404262567900),
   (132477, true, 220323, 1, 82633320),
   (132483, true, 56999175025, 502, 11029565623483745),
   (132485, true, 1019453697343225, 37202, 32019208167644771967675),
   (132486, true, 13734382, 3, 50707338344),
   (132549, true, 491632357225, 1924, 21594940515604405),
   (132553, false, 93025, 1, 28800540),
   (132559, false, 3337929, 65, 1023214689756)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints668

#print axioms CongruentPoints668.on_curve
#print axioms CongruentPoints668.indep
#print axioms CongruentPoints668.count
