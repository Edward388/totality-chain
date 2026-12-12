/-
  bsd/CongruentPoints858.lean — T39 goal G871: points for congruent curves in 170401–170600 with Tunnell A = 2B
  (n = 170407, 170409, 170410, 170430, 170473, 170495, 170519, 170526, 170555, 170565, 170566, 170578, 170591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints858
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (170407, true, 143549375, 29, 98807905800),
   (170409, true, 11255344041, 1, 1194093025794720),
   (170410, true, 285610, 1, 122491200),
   (170430, true, 320346, 1, 153523656),
   (170473, true, 48851614508449, 15515, 185261421801776124168),
   (170495, true, 212344020720, 991, 60177120539854500),
   (170519, true, 8649481, 1, 25433179800),
   (170526, false, 480534, 5, 2936405736),
   (170555, true, 172480, 1, 10672200),
   (170565, true, 5574862225, 106, 390878498465425),
   (170566, true, 197516, 1, 44264220),
   (170578, true, 105262777855225, 24624, 200734589283808359565),
   (170591, true, 61310216881, 553, 7975220354108400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints858

#print axioms CongruentPoints858.on_curve
#print axioms CongruentPoints858.indep
#print axioms CongruentPoints858.count
