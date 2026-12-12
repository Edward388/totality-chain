/-
  bsd/CongruentPoints806.lean — T39 goal G857: points for congruent curves in 160001–160200 with Tunnell A = 2B
  (n = 160045, 160055, 160095, 160114, 160115, 160121, 160134), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints806
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (160045, false, 160000, 1, 1518000),
   (160055, true, 168486057180, 857, 49544700426380250),
   (160095, false, 17246775, 22, 313721041725),
   (160114, true, 169362, 1, 22716624),
   (160115, true, 592261072225, 1222, 417002685574639575),
   (160121, true, 171873, 1, 25895532),
   (160134, false, 154587, 1, 16427763)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints806

#print axioms CongruentPoints806.on_curve
#print axioms CongruentPoints806.indep
#print axioms CongruentPoints806.count
