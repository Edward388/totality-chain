/-
  bsd/CongruentPoints1008.lean — T39 goal G886: points for congruent curves in 200401–200600 with Tunnell A = 2B
  (n = 200415, 200419, 200447, 200449, 200499, 200521, 200531, 200541, 200569, 200571), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1008
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (200415, true, 87830671260, 631, 10875312459296550),
   (200419, true, 384449549, 23, 7245741028680),
   (200447, true, 80795220025, 522, 16923146379736805),
   (200449, false, 3254416, 5, 6874436052),
   (200499, false, 217671, 2, 360127845),
   (200521, false, 115442975, 24, 39024210385),
   (200531, true, 735392296475, 709, 624683103669515280),
   (200541, true, 1877793, 2, 2326585527),
   (200569, true, 249501249001, 823, 104532235230705240),
   (200571, false, 15043063775, 3572, 313871357174768945)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1008

#print axioms CongruentPoints1008.on_curve
#print axioms CongruentPoints1008.indep
#print axioms CongruentPoints1008.count
