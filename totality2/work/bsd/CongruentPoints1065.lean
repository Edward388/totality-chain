/-
  bsd/CongruentPoints1065.lean — T39 goal G891: points for congruent curves in 211801–212000 with Tunnell A = 2B
  (n = 211830, 211854, 211890, 211915, 211935, 211947, 211981, 211990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1065
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (211830, true, 28058206, 3, 148280828696),
   (211854, true, 301418394, 35, 2661556147272),
   (211890, true, 1018081, 2, 569107279),
   (211915, true, 11560112797741225, 208832, 746655132448341518258325),
   (211935, true, 594015, 1, 427690800),
   (211947, false, 31609677, 79, 7434768446820),
   (211981, false, 22253, 1, 31447416),
   (211990, false, 11254610, 9, 43506780200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1065

#print axioms CongruentPoints1065.on_curve
#print axioms CongruentPoints1065.indep
#print axioms CongruentPoints1065.count
