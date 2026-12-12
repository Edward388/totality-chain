/-
  bsd/CongruentPoints69.lean — T39 goal G123: points for congruent curves in 13001–13200 with Tunnell A = 2B
  (n = 13015, 13019, 13039, 13045, 13055, 13065, 13101, 13110, 13114, 13134, 13135, 13154, 13169, 13179, 13195), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints69
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (13015, true, 469225, 6, 17361325),
   (13019, true, 334839294409, 3306, 175390168019800195),
   (13039, true, 243049, 4, 61474635),
   (13045, false, 581405, 9, 672758900),
   (13055, true, 22954293180, 479, 3447993374375550),
   (13065, true, 319225, 3, 167680700),
   (13101, true, 189668089081, 2666, 71962347458326715),
   (13110, true, 415150, 1, 267356600),
   (13114, true, 13778, 1, 496008),
   (13134, false, 799867167, 1684, 1053149324787153),
   (13135, true, 18176, 1, 1693776),
   (13154, false, 1296, 1, 471240),
   (13169, true, 13998133409, 995, 602909082838452),
   (13179, true, 559728, 1, 418644252),
   (13195, true, 243049, 2, 116963757)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints69

#print axioms CongruentPoints69.on_curve
#print axioms CongruentPoints69.indep
#print axioms CongruentPoints69.count
