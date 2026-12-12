/-
  bsd/CongruentPoints191.lean — T39 goal G256: points for congruent curves in 37001–37200 with Tunnell A = 2B
  (n = 37009, 37033, 37037, 37057, 37065, 37070, 37077, 37101, 37122, 37135, 37141, 37149, 37165, 37185, 37198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints191
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (37009, false, 17, 1, 152592),
   (37033, false, 568516, 5, 550957602),
   (37037, false, 65598533, 453, 61554965512040),
   (37057, true, 28871976760225, 8016, 154608284056924844785),
   (37065, true, 3115225, 2, 5492141675),
   (37070, true, 43120, 1, 4573800),
   (37077, true, 26954979, 25, 71484604308),
   (37101, true, 9238149, 7, 27529684020),
   (37122, false, 79350, 11, 1265092920),
   (37135, true, 38353955005249, 30910, 90216508463533199943),
   (37141, true, 61328147725, 11, 15187621695344280),
   (37149, false, 33958043, 157, 5332353280856),
   (37165, true, 209010198124225, 57078, 2463028702880955365575),
   (37185, true, 42025, 1, 4013900),
   (37198, true, 59248, 1, 11224920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints191

#print axioms CongruentPoints191.on_curve
#print axioms CongruentPoints191.indep
#print axioms CongruentPoints191.count
