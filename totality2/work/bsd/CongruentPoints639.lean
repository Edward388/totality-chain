/-
  bsd/CongruentPoints639.lean — T39 goal G831: points for congruent curves in 126601–126800 with Tunnell A = 2B
  (n = 126605, 126614, 126615, 126623, 126637, 126638, 126645, 126685, 126701, 126735, 126737, 126755, 126785, 126799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints639
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (126605, true, 534645, 1, 379810500),
   (126614, true, 1555850, 1, 1934232720),
   (126615, true, 126960, 1, 3332700),
   (126623, true, 8337823616114898361, 1856060, 24042736158682346550806580141),
   (126637, false, 650182525, 199, 126795371737560),
   (126638, true, 11791088, 1, 40486083960),
   (126645, false, 59405, 1, 27260900),
   (126685, true, 9712911612351025, 11312, 957245977674002970213975),
   (126701, true, 13500693600241, 10010, 16875615142534431711),
   (126735, true, 191535, 1, 62850600),
   (126737, true, 2407287545804047201, 476510, 3734744707195594931018134551),
   (126755, true, 1311025, 2, 1384322175),
   (126785, true, 1613227225, 39, 64330674703300),
   (126799, true, 13425097035291841, 90585, 1550843310051474078722264)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints639

#print axioms CongruentPoints639.on_curve
#print axioms CongruentPoints639.indep
#print axioms CongruentPoints639.count
