/-
  bsd/CongruentPoints822.lean — T39 goal G858: points for congruent curves in 163201–163400 with Tunnell A = 2B
  (n = 163217, 163218, 163234, 163281, 163306, 163319, 163385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints822
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (163217, true, 730151451121, 2100, 104750242684900919),
   (163218, true, 25838955025, 368, 2151107714159495),
   (163234, true, 386896980071809, 19126, 7518966337669418124255),
   (163281, false, 879231, 7, 7456669200),
   (163306, false, 28141542, 107, 9917322647232),
   (163319, true, 116062484031, 635, 32558887764005304),
   (163385, true, 230625, 1, 78166500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints822

#print axioms CongruentPoints822.on_curve
#print axioms CongruentPoints822.indep
#print axioms CongruentPoints822.count
