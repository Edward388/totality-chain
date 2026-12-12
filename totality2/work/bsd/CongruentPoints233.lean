/-
  bsd/CongruentPoints233.lean — T39 goal G303: points for congruent curves in 45401–45600 with Tunnell A = 2B
  (n = 45415, 45426, 45430, 45445, 45474, 45479, 45510, 45526, 45539, 45545, 45565, 45579), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints233
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (45415, true, 2661319, 3, 4290046228),
   (45426, false, 6226176, 943, 100794903501600),
   (45430, true, 289100, 1, 153512100),
   (45445, true, 4035174196966441, 64240, 256049462808120395467989),
   (45474, true, 4418557, 3, 9248039801),
   (45479, true, 43731769, 31, 10056785880),
   (45510, true, 670810, 1, 548147600),
   (45526, true, 728433, 4, 4247433),
   (45539, true, 3540177, 8, 3781169049),
   (45545, true, 69781033921, 666, 17644059833405831),
   (45565, true, 491401, 2, 319902051),
   (45579, false, 4107, 1, 2909088)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints233

#print axioms CongruentPoints233.on_curve
#print axioms CongruentPoints233.indep
#print axioms CongruentPoints233.count
