/-
  bsd/CongruentPoints96.lean — T39 goal G154: points for congruent curves in 18001–18200 with Tunnell A = 2B
  (n = 18005, 18006, 18010, 18015, 18023, 18030, 18031, 18034, 18038, 18042, 18046, 18051, 18055, 18069, 18070, 18078, 18085, 18087, 18095, 18102, 18103, 18109, 18154, 18161, 18165, 18167, 18174, 18183), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints96
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (18005, true, 77132355960765625, 2041666, 4941601299191361391006875),
   (18006, true, 632446420225, 4366, 422451123222666655),
   (18010, true, 82810, 1, 23259600),
   (18015, true, 21660, 1, 1769850),
   (18023, true, 337920153481, 230, 196435244639281629),
   (18030, false, 206670, 23, 4334990400),
   (18031, true, 392375761059529, 46697, 7733245339877390845980),
   (18034, true, 19602, 1, 1075536),
   (18038, true, 2804909, 5, 4636514577),
   (18042, true, 1564513, 8, 1320412015),
   (18046, false, 5674104527, 1334, 2380971727087863),
   (18051, false, 1829883, 13, 3301830576),
   (18055, true, 4003860931225, 6657, 7849985348806503400),
   (18069, true, 5727873, 14, 10774129113),
   (18070, true, 2511730, 11, 1959149400),
   (18078, false, 263327, 4, 61414255),
   (18085, false, 60516, 25, 2780528898),
   (18087, false, 233289, 5, 187089084),
   (18095, true, 2112880, 9, 2212109900),
   (18102, false, 2100, 17, 239736420),
   (18103, true, 98373186025, 2261, 10462575403805820),
   (18109, true, 1041859, 1, 1063280400),
   (18154, true, 260362, 1, 132528144),
   (18161, true, 105625, 1, 33816900),
   (18165, true, 148167255625, 2856, 80115866397125),
   (18167, true, 7746572303, 329, 659479105402020),
   (18174, false, 9328826, 107, 634884388840),
   (18183, true, 21025, 1, 1530620)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 28 := rfl

end CongruentPoints96

#print axioms CongruentPoints96.on_curve
#print axioms CongruentPoints96.indep
#print axioms CongruentPoints96.count
