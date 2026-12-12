/-
  bsd/CongruentPoints1063.lean — T39 goal G891: points for congruent curves in 211401–211600 with Tunnell A = 2B
  (n = 211405, 211430, 211431, 211434, 211478, 211497, 211530, 211535, 211542, 211547, 211555, 211562, 211593, 211594, 211595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1063
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (211405, true, 4131405, 1, 8386434000),
   (211430, false, 8217620, 7, 18085238100),
   (211431, false, 2213769, 5, 7141584996),
   (211434, true, 7173036, 5, 12986689716),
   (211478, false, 124722, 1, 60314280),
   (211497, true, 3042303, 1, 5293607220),
   (211530, false, 6875, 1, 17529875),
   (211535, true, 496270936225, 1443, 161062801321678300),
   (211542, true, 317010368896225, 28086, 4799049107386601819215),
   (211547, true, 1224222489, 10, 42827791481013),
   (211555, true, 486849194395, 1401, 177339443644332100),
   (211562, true, 406250, 1, 221052000),
   (211593, true, 224188045225, 1023, 16574670027377560),
   (211594, false, 169848647, 102, 28604756462093),
   (211595, true, 164235807100, 651, 55761124051831850)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints1063

#print axioms CongruentPoints1063.on_curve
#print axioms CongruentPoints1063.indep
#print axioms CongruentPoints1063.count
