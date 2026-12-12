/-
  bsd/CongruentPoints976.lean — T39 goal G883: points for congruent curves in 194001–194200 with Tunnell A = 2B
  (n = 194005, 194010, 194033, 194055, 194059, 194090, 194099, 194142, 194155, 194161, 194190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints976
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (194005, true, 6246961, 4, 13549658409),
   (194010, true, 8652846, 5, 21078332856),
   (194033, true, 7166656113771025, 191198, 86641473426602999913105),
   (194055, true, 3984642768649, 4521, 760746970934599168),
   (194059, true, 398498021851, 745, 242195805142537224),
   (194090, true, 89126155642225, 5068, 840092952324689069175),
   (194099, true, 337747, 1, 160634376),
   (194142, true, 732108, 1, 603989100),
   (194155, true, 593021, 1, 431503644),
   (194161, false, 698896, 5, 4015681692),
   (194190, true, 230640, 1, 59761800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints976

#print axioms CongruentPoints976.on_curve
#print axioms CongruentPoints976.indep
#print axioms CongruentPoints976.count
