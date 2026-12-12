/-
  bsd/CongruentPoints997.lean — T39 goal G885: points for congruent curves in 198201–198400 with Tunnell A = 2B
  (n = 198253, 198255, 198257, 198314, 198331, 198361, 198365), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints997
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (198253, true, 69687050407129, 5590, 579435674001663276117),
   (198255, true, 42458008392361, 5621, 273628135597485084184),
   (198257, true, 1345242307227025, 82016, 6477194699764475597895),
   (198314, true, 27591228506, 85, 4576886835552096),
   (198331, true, 755363, 1, 633464748),
   (198361, true, 807753241, 62, 7576184122635),
   (198365, true, 3851111664758253025, 1904566, 7424431714132100677736618775)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints997

#print axioms CongruentPoints997.on_curve
#print axioms CongruentPoints997.indep
#print axioms CongruentPoints997.count
