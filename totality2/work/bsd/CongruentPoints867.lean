/-
  bsd/CongruentPoints867.lean — T39 goal G872: points for congruent curves in 172201–172400 with Tunnell A = 2B
  (n = 172205, 172230, 172231, 172254, 172270, 172285, 172289, 172309, 172319, 172326, 172334, 172339, 172361, 172374), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints867
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (172205, true, 2499245, 1, 3941666400),
   (172230, false, 24336, 1, 26598312),
   (172231, true, 1196952409, 70, 29366189929173),
   (172254, true, 9130146, 7, 10518702480),
   (172270, true, 671023045, 19, 17307444571725),
   (172285, true, 40634823957025, 13806, 152566496354924110025),
   (172289, true, 40193128521, 431, 4874624291338620),
   (172309, true, 5362826961255625, 4158, 392726863524837628454275),
   (172319, false, 8722143, 17, 144802919976),
   (172326, true, 216832, 1, 61282144),
   (172334, true, 3374802, 1, 6191636736),
   (172339, false, 8986503236, 507, 4112159197439350),
   (172361, false, 75262887, 23, 446518848048),
   (172374, false, 115926, 1, 43434720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints867

#print axioms CongruentPoints867.on_curve
#print axioms CongruentPoints867.indep
#print axioms CongruentPoints867.count
