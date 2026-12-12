/-
  bsd/CongruentPoints417.lean — T39 goal G633: points for congruent curves in 82201–82400 with Tunnell A = 2B
  (n = 82205, 82230, 82246, 82254, 82259, 82263, 82274, 82290, 82297, 82302, 82309, 82334, 82335, 82346, 82381, 82390, 82394, 82399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints417
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (82205, false, 60516, 1, 13686702),
   (82230, true, 346275267889012225, 20178, 203766229283160485700178975),
   (82246, false, 19942, 7, 569101728),
   (82254, false, 79350, 1, 6102360),
   (82259, true, 3659569, 4, 6532330665),
   (82263, true, 2601769, 5, 2570547772),
   (82274, false, 5542862, 27, 140603018192),
   (82290, false, 2275290, 7, 5021379000),
   (82297, true, 1088153, 1, 1131851160),
   (82302, true, 390225, 2, 130881465),
   (82309, true, 172197, 1, 62764296),
   (82334, false, 2039184, 5, 400179864),
   (82335, true, 59760240, 17, 423774801900),
   (82346, true, 7064334178, 201, 523790262655352),
   (82381, true, 904148669974225, 44574, 26737711761544934645105),
   (82390, true, 7687134, 5, 20533756152),
   (82394, false, 1557504, 5, 1682331456),
   (82399, true, 91191302896, 127, 27534931753847460)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints417

#print axioms CongruentPoints417.on_curve
#print axioms CongruentPoints417.indep
#print axioms CongruentPoints417.count
