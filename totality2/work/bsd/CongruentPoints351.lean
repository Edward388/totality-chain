/-
  bsd/CongruentPoints351.lean — T39 goal G480: points for congruent curves in 69001–69200 with Tunnell A = 2B
  (n = 69006, 69015, 69069, 69078, 69085, 69126, 69145, 69146, 69167, 69179, 69186, 69190, 69194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints351
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (69006, true, 3116400, 1, 5500134360),
   (69015, true, 70225, 1, 3439700),
   (69069, true, 9326317, 1, 28480876424),
   (69078, true, 12064725, 13, 10576050165),
   (69085, true, 2839225, 2, 4761380325),
   (69126, false, 12482, 1, 7596008),
   (69145, true, 753533518819225, 44232, 20348851414194796350275),
   (69146, false, 28322, 1, 10615752),
   (69167, true, 70225, 1, 3218160),
   (69179, false, 5436299, 9, 3167746120),
   (69186, true, 5621850, 1, 13328644680),
   (69190, false, 2238016, 13, 17169499248),
   (69194, true, 82548442, 27, 593688394864)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints351

#print axioms CongruentPoints351.on_curve
#print axioms CongruentPoints351.indep
#print axioms CongruentPoints351.count
