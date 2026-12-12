/-
  bsd/CongruentPoints449.lean — T39 goal G681: points for congruent curves in 88601–88800 with Tunnell A = 2B
  (n = 88615, 88618, 88619, 88630, 88631, 88639, 88655, 88679, 88689, 88698, 88705, 88710, 88711, 88733, 88755, 88765, 88770, 88791, 88795, 88798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints449
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (88615, true, 11747308225, 129, 1263160477038700),
   (88618, true, 2601900, 1, 4194535380),
   (88619, true, 1491820402801, 2502, 1691441808581122145),
   (88630, false, 4250420, 7, 1837592100),
   (88631, true, 309089908388209, 40908, 4767567526608274572535),
   (88639, true, 16059225625, 357, 1446429208677200),
   (88655, true, 1753013161, 14, 73393302195891),
   (88679, true, 110211384361, 679, 33977398613272920),
   (88689, true, 180625, 1, 66874600),
   (88698, false, 254968447247, 2044, 135788259548262455),
   (88705, false, 41616, 1, 15980748),
   (88710, false, 17424, 1, 11481624),
   (88711, true, 3114223, 1, 5493489372),
   (88733, true, 813956848745041, 36740, 22969337226063935779161),
   (88755, true, 628849, 2, 411605857),
   (88765, false, 21136484, 27, 281181384386),
   (88770, true, 1809025, 4, 1506917825),
   (88791, true, 98265354864, 689, 27825703859422260),
   (88795, true, 453005, 1, 298983300),
   (88798, true, 135949738, 37, 709657632360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints449

#print axioms CongruentPoints449.on_curve
#print axioms CongruentPoints449.indep
#print axioms CongruentPoints449.count
