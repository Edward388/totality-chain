/-
  bsd/CongruentPoints850.lean — T39 goal G870: points for congruent curves in 168801–169000 with Tunnell A = 2B
  (n = 168810, 168823, 168834, 168861, 168870, 168882, 168889, 168909, 168910, 168929, 168931, 168937, 168961, 168990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints850
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (168810, true, 26294640, 7, 127989160200),
   (168823, false, 1234375, 23, 99213177000),
   (168834, false, 433040514, 65, 11795708985984),
   (168861, true, 157246243, 29, 846685793492),
   (168870, true, 61132656, 19, 35682623496),
   (168882, false, 12751242, 13, 91179942840),
   (168889, true, 297689, 1, 133752360),
   (168909, true, 1886547, 1, 2580796296),
   (168910, true, 3064510, 3, 4658055200),
   (168929, true, 3396753, 4, 3791650233),
   (168931, true, 45514621995908597401, 6195198, 303930724699418549037095769355),
   (168937, true, 4797274809833922025, 1250112, 10491394669991418821535436555),
   (168961, false, 136161, 1, 36914760),
   (168990, true, 44898953100, 221, 9351678181286700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints850

#print axioms CongruentPoints850.on_curve
#print axioms CongruentPoints850.indep
#print axioms CongruentPoints850.count
