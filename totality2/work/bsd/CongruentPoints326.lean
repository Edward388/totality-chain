/-
  bsd/CongruentPoints326.lean — T39 goal G409: points for congruent curves in 64001–64200 with Tunnell A = 2B
  (n = 64001, 64010, 64014, 64045, 64046, 64059, 64070, 64077, 64079, 64103, 64110), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints326
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (64001, true, 66049, 1, 4194240),
   (64010, false, 1600, 1, 2559600),
   (64014, true, 69683469, 23, 508389476625),
   (64045, false, 718205, 7, 2588949000),
   (64046, true, 131885124350, 877, 44429130564640080),
   (64059, true, 79707, 1, 13390776),
   (64070, true, 26489677430, 131, 4307651646902400),
   (64077, false, 2236166400, 239, 137023005122640),
   (64079, false, 1932100, 13, 14811285390),
   (64103, true, 4864365025, 258, 162898506050345),
   (64110, false, 61206, 1, 4719528)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints326

#print axioms CongruentPoints326.on_curve
#print axioms CongruentPoints326.indep
#print axioms CongruentPoints326.count
