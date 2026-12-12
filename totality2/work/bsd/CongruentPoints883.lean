/-
  bsd/CongruentPoints883.lean — T39 goal G873: points for congruent curves in 175401–175600 with Tunnell A = 2B
  (n = 175407, 175453, 175461, 175483, 175546, 175559, 175565, 175566, 175570, 175585, 175586, 175595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints883
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (175407, true, 173828337, 22, 1999895017185),
   (175453, true, 4101165787719025, 21114, 262592301478739207650145),
   (175461, false, 49181074943, 668, 13510234846819711),
   (175483, true, 41619127627, 459, 3899172150053180),
   (175546, false, 22743, 158, 660889706421),
   (175559, true, 177241, 1, 10255560),
   (175565, false, 152100, 1, 34197150),
   (175566, false, 2547534, 7, 13114957680),
   (175570, true, 158890850, 29, 739795797600),
   (175585, true, 3083025625, 9, 171183176330500),
   (175586, true, 58416051993068641, 538638, 6909466996950338513684465),
   (175595, true, 63014845180, 279, 15441855104025350)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints883

#print axioms CongruentPoints883.on_curve
#print axioms CongruentPoints883.indep
#print axioms CongruentPoints883.count
