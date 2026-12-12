/-
  bsd/CongruentPoints168.lean — T39 goal G230: points for congruent curves in 32401–32600 with Tunnell A = 2B
  (n = 32402, 32405, 32415, 32430, 32431, 32439, 32457, 32466, 32485, 32494, 32505, 32513, 32518, 32565, 32595, 32599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints168
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (32402, true, 61823033, 2, 486098752845),
   (32405, false, 7188005, 27, 60331881500),
   (32415, false, 441, 1, 680652),
   (32430, true, 35056830, 29, 130411407600),
   (32431, true, 319225, 3, 73038680),
   (32439, true, 31887537, 31, 37882393956),
   (32457, true, 5179397637241, 11890, 5467532634126036539),
   (32466, true, 825846, 5, 138555144),
   (32485, true, 7895446765, 237, 682568899933600),
   (32494, false, 139167, 8, 774063633),
   (32505, true, 293095, 3, 9716300),
   (32513, false, 729316, 5, 306469002),
   (32518, false, 3854519, 30, 56957598629),
   (32565, true, 69610944, 7, 580633585272),
   (32595, true, 1069116, 1, 1104931386),
   (32599, false, 1030225, 61, 123115951560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints168

#print axioms CongruentPoints168.on_curve
#print axioms CongruentPoints168.indep
#print axioms CongruentPoints168.count
