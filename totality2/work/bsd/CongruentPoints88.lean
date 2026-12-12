/-
  bsd/CongruentPoints88.lean — T39 goal G142: points for congruent curves in 16401–16600 with Tunnell A = 2B
  (n = 16409, 16413, 16417, 16419, 16422, 16426, 16430, 16445, 16465, 16471, 16478, 16482, 16485, 16505, 16510, 16530, 16531, 16539, 16565, 16583, 16590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints88
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (16409, true, 7643130625, 146, 667500631160025),
   (16413, true, 48387, 1, 10012680),
   (16417, true, 11249820346632784225, 17912664, 33340700681476471721231309935),
   (16419, true, 24843, 1, 2938572),
   (16422, true, 977109, 5, 876466773),
   (16426, true, 33282, 1, 5280744),
   (16430, true, 12325786, 27, 10214715016),
   (16445, false, 464947691, 661, 154606473308352),
   (16465, true, 297025, 3, 140293900),
   (16471, false, 2401, 5, 20176632),
   (16478, false, 2527, 4, 13252785),
   (16482, true, 181138, 3, 44243920),
   (16485, true, 2963835, 13, 1741023900),
   (16505, true, 218005225, 22, 3216685403475),
   (16510, false, 20822490, 157, 1854571017000),
   (16530, true, 37845, 1, 6622875),
   (16531, true, 3183780625, 438, 15844409542225),
   (16539, true, 821437, 7, 121572676),
   (16565, true, 9698098669155625, 499798, 863761024532622134077875),
   (16583, true, 236992, 1, 115089240),
   (16590, true, 5991360, 11, 13817574000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints88

#print axioms CongruentPoints88.on_curve
#print axioms CongruentPoints88.indep
#print axioms CongruentPoints88.count
