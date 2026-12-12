/-
  bsd/CongruentPoints148.lean — T39 goal G208: points for congruent curves in 28401–28600 with Tunnell A = 2B
  (n = 28406, 28421, 28441, 28446, 28455, 28462, 28470, 28509, 28511, 28535, 28545, 28565, 28574, 28581, 28587, 28589, 28598), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints148
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (28406, true, 14766206, 5, 56676178104),
   (28421, true, 60368981401, 1116, 12015404126735165),
   (28441, true, 30880249, 31, 79866759960),
   (28446, true, 110946, 1, 35719200),
   (28455, false, 26460420, 31, 35493069150),
   (28462, false, 5438275, 479, 15228841725735),
   (28470, false, 15995906, 203, 4691844339272),
   (28509, true, 231361, 2, 96827705),
   (28511, true, 1100182561, 193, 9529634139360),
   (28535, true, 19705158135, 47, 2766098649841800),
   (28545, true, 29929, 1, 1556308),
   (28565, false, 676, 1, 742482),
   (28574, true, 42494111881, 900, 7346436336645029),
   (28581, false, 151827716, 1025, 369994381006202),
   (28587, true, 108476328548809, 61600, 5406044273159055877),
   (28589, false, 26411, 1, 1778700),
   (28598, false, 53508991, 100, 2054994334527)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints148

#print axioms CongruentPoints148.on_curve
#print axioms CongruentPoints148.indep
#print axioms CongruentPoints148.count
