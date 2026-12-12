/-
  bsd/CongruentPoints1041.lean — T39 goal G889: points for congruent curves in 207001–207200 with Tunnell A = 2B
  (n = 207015, 207021, 207030, 207053, 207077, 207079, 207095, 207129, 207138, 207151), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1041
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (207015, true, 86968959025, 249, 25366731621903100),
   (207021, false, 521924619, 175, 144350331244596),
   (207030, true, 8322606, 1, 24002395704),
   (207053, true, 16257349833601969, 219600, 1635846334173959234238953),
   (207077, true, 5447429, 5, 3956707092),
   (207079, true, 38694430681, 431, 823675968386040),
   (207095, false, 2265025, 17, 90010407900),
   (207129, true, 2157961, 3, 1596891140),
   (207138, true, 188184873, 14, 2520736373835),
   (207151, false, 207025, 1, 3286920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1041

#print axioms CongruentPoints1041.on_curve
#print axioms CongruentPoints1041.indep
#print axioms CongruentPoints1041.count
