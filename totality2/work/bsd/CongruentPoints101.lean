/-
  bsd/CongruentPoints101.lean — T39 goal G159: points for congruent curves in 19001–19200 with Tunnell A = 2B
  (n = 19005, 19006, 19014, 19030, 19046, 19047, 19065, 19095, 19106, 19146, 19147, 19149, 19173, 19182, 19194, 19195, 19199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints101
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (19005, false, 776559504, 419, 90425280833244),
   (19006, true, 29068, 1, 3749772),
   (19014, true, 1337920189225, 7268, 1022359554017468245),
   (19030, true, 172480, 3, 8470000),
   (19046, true, 22898, 1, 1923432),
   (19047, false, 8171949369, 995, 1536264104830596),
   (19065, true, 1755625, 3, 2315066500),
   (19095, true, 3838095, 7, 7292380500),
   (19106, true, 37538, 1, 6260352),
   (19146, true, 22188, 1, 1670292),
   (19147, true, 10582031161, 500, 970826196655341),
   (19149, true, 3171961, 6, 5514234245),
   (19173, true, 79233, 2, 5602905),
   (19182, false, 17368703, 36, 74124487745),
   (19194, true, 208849, 2, 88760825),
   (19195, true, 609005, 1, 475023900),
   (19199, true, 37249, 1, 6160560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints101

#print axioms CongruentPoints101.on_curve
#print axioms CongruentPoints101.indep
#print axioms CongruentPoints101.count
