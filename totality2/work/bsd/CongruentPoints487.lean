/-
  bsd/CongruentPoints487.lean — T39 goal G733: points for congruent curves in 96201–96400 with Tunnell A = 2B
  (n = 96209, 96213, 96222, 96227, 96239, 96251, 96254, 96265, 96271, 96294, 96311, 96338, 96385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints487
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (96209, true, 186543, 1, 69026832),
   (96213, true, 1936440025, 122, 57359935269845),
   (96222, true, 361978, 1, 209947240),
   (96227, true, 13486843262171161, 168020, 1534164238047908434054659),
   (96239, true, 267985334929, 1445, 91783675625887908),
   (96251, true, 576549, 1, 431634840),
   (96254, false, 444771, 7, 3131434935),
   (96265, false, 20449, 1, 13451724),
   (96271, true, 214124689, 47, 365527657440),
   (96294, true, 70246473, 8, 586487803077),
   (96311, true, 311960097, 56, 1379047000911),
   (96338, true, 6488141, 5, 15345660561),
   (96385, false, 342065, 7, 2754975600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints487

#print axioms CongruentPoints487.on_curve
#print axioms CongruentPoints487.indep
#print axioms CongruentPoints487.count
