/-
  bsd/CongruentPoints736.lean — T39 goal G845: points for congruent curves in 146001–146200 with Tunnell A = 2B
  (n = 146010, 146049, 146055, 146095, 146109, 146154, 146165, 146166, 146190, 146198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints736
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (146010, true, 246490, 1, 98596000),
   (146049, false, 2692881, 41, 402854997600),
   (146055, true, 45150858480, 193, 9524083514645700),
   (146095, true, 332145, 1, 171910200),
   (146109, false, 24538628, 19, 231284309626),
   (146154, true, 231852, 1, 86664276),
   (146165, true, 208444, 1, 67848522),
   (146166, false, 118061274603, 1901, 176903338696195221),
   (146190, true, 38769610, 1, 241398218600),
   (146198, false, 20835828, 31, 634221702660)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints736

#print axioms CongruentPoints736.on_curve
#print axioms CongruentPoints736.indep
#print axioms CongruentPoints736.count
