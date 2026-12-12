/-
  bsd/CongruentPoints108.lean — T39 goal G167: points for congruent curves in 20401–20600 with Tunnell A = 2B
  (n = 20405, 20410, 20415, 20431, 20438, 20445, 20447, 20454, 20470, 20474, 20514, 20526, 20539, 20553, 20559, 20566, 20586, 20589, 20590, 20597, 20598), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints108
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (20405, true, 30899, 1, 4078668),
   (20410, false, 3600, 1, 1205400),
   (20415, true, 5112324492025, 13609, 7780170420865843100),
   (20431, true, 9279276241, 367, 853653194887920),
   (20438, true, 87362, 1, 25105080),
   (20445, true, 91050045025, 1256, 25692435069297425),
   (20447, true, 21025, 1, 709920),
   (20454, false, 13254, 1, 1793520),
   (20470, false, 19220, 1, 976500),
   (20474, true, 4259578, 7, 8543927568),
   (20514, true, 4869228, 11, 9243682812),
   (20526, false, 53745318, 293, 12912424266456),
   (20539, true, 203228, 1, 91147758),
   (20553, true, 1221025, 7, 762896420),
   (20559, true, 353241, 1, 209589660),
   (20566, true, 178766, 1, 75081720),
   (20586, true, 33282, 1, 4770936),
   (20589, false, 15669059423, 1404, 4686424730738191),
   (20590, false, 724271, 24, 10074372967),
   (20597, false, 3641283, 17, 8985585300),
   (20598, false, 166464, 5, 198819216)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints108

#print axioms CongruentPoints108.on_curve
#print axioms CongruentPoints108.indep
#print axioms CongruentPoints108.count
