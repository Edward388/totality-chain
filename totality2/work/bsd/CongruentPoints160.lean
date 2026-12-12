/-
  bsd/CongruentPoints160.lean — T39 goal G222: points for congruent curves in 30801–31000 with Tunnell A = 2B
  (n = 30805, 30810, 30814, 30819, 30846, 30866, 30877, 30881, 30894, 30914, 30947, 30958, 30966, 30970, 30977, 30979, 30985, 30989, 30995, 30999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints160
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (30805, true, 51005, 1, 9180900),
   (30810, false, 936975, 16, 7580702025),
   (30814, true, 564592, 3, 369525464),
   (30819, true, 98120883, 23, 958435726248),
   (30846, true, 337657, 2, 182638099),
   (30866, true, 20711086, 25, 34297558416),
   (30877, false, 6171011, 15, 7927499888),
   (30881, true, 38878053579784225, 429352, 7583164362324217074085455),
   (30894, true, 58482, 1, 12008304),
   (30914, true, 11654578, 19, 11468104752),
   (30947, false, 77296303, 176, 8400532319655),
   (30958, true, 2126350, 7, 2172793440),
   (30966, false, 363, 1, 589941),
   (30970, true, 1668422034, 31, 68138060117448),
   (30977, true, 479829025, 17, 10508825265120),
   (30979, true, 1028646603295441, 94686, 31765952293547202428815),
   (30985, false, 585225, 13, 3980799900),
   (30989, true, 68337717525, 1219, 13199726224044360),
   (30995, true, 3266712834025, 1798, 5901494940253538925),
   (30999, false, 15876, 1, 3354750)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints160

#print axioms CongruentPoints160.on_curve
#print axioms CongruentPoints160.indep
#print axioms CongruentPoints160.count
