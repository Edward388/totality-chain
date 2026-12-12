/-
  bsd/CongruentPoints851.lean — T39 goal G870: points for congruent curves in 169001–169200 with Tunnell A = 2B
  (n = 169005, 169021, 169034, 169035, 169045, 169069, 169070, 169071, 169094, 169139, 169162, 169190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints851
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (169005, true, 6681331, 1, 17264559304),
   (169021, false, 2802276, 5, 5294264382),
   (169034, true, 15464716, 7, 51357403140),
   (169035, true, 230640, 1, 75357900),
   (169045, true, 961303772521, 2108, 588141592411609269),
   (169069, true, 1109329137267649, 65130, 28188257105985464675143),
   (169070, true, 284229, 1, 121807917),
   (169071, false, 6472332447, 446, 2655057252559383),
   (169094, true, 172044, 1, 13158180),
   (169139, true, 18085864131, 11, 2432252272311420),
   (169162, true, 207088, 1, 54360600),
   (169190, false, 17228811060, 1327, 39040629723975300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints851

#print axioms CongruentPoints851.on_curve
#print axioms CongruentPoints851.indep
#print axioms CongruentPoints851.count
