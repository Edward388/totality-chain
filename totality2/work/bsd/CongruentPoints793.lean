/-
  bsd/CongruentPoints793.lean — T39 goal G855: points for congruent curves in 157401–157600 with Tunnell A = 2B
  (n = 157402, 157405, 157406, 157418, 157434, 157443, 157454, 157465, 157470, 157471, 157474, 157515, 157534, 157551, 157591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints793
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (157402, false, 98, 1, 1558200),
   (157405, true, 39666697225, 502, 4892047074525),
   (157406, true, 16606333, 9, 43359135463),
   (157418, false, 460213879, 70, 13279507550331),
   (157434, true, 732108, 1, 611760708),
   (157443, false, 82264177424, 1555, 106611947871038324),
   (157454, true, 132576268, 29, 74375286348),
   (157465, false, 53361, 1, 34222188),
   (157470, true, 57186641974225, 4726, 431637304393361651975),
   (157471, true, 8023473, 4, 21577454697),
   (157474, true, 77612649919000381249, 21933968, 148480746853244997069529497825),
   (157515, false, 75615, 2, 172002825),
   (157534, true, 178850, 1, 35810880),
   (157551, false, 3560769, 5, 3177156996),
   (157591, true, 9697303, 1, 30193891728)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints793

#print axioms CongruentPoints793.on_curve
#print axioms CongruentPoints793.indep
#print axioms CongruentPoints793.count
