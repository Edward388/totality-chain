/-
  bsd/CongruentPoints936.lean — T39 goal G879: points for congruent curves in 186001–186200 with Tunnell A = 2B
  (n = 186051, 186070, 186082, 186086, 186110, 186123, 186145, 186153, 186199), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints936
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (186051, true, 694083, 1, 557090352),
   (186070, true, 214245, 1, 49157325),
   (186082, true, 78225268695025, 17366, 482000125356021220905),
   (186086, true, 73409350, 9, 615564666080),
   (186110, true, 50130775710, 487, 5321064056930400),
   (186123, false, 48455127, 74, 7086666471885),
   (186145, true, 324830656945, 1203, 103446072641696500),
   (186153, false, 1280697, 7, 10220352120),
   (186199, true, 120361107588241, 25254, 215256313844370505135)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints936

#print axioms CongruentPoints936.on_curve
#print axioms CongruentPoints936.indep
#print axioms CongruentPoints936.count
