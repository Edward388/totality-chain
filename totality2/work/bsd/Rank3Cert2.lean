/-
  bsd/Rank3Cert2.lean — T39 cycle 435 (goal G150): rank ≥ 3 for 27 congruent curves y² = x³ − n²x in the block
  searches (n = 2605, 2774, 3502, 4199, 4669, 4895, 6286, 6671, 7230, 7766, 8005, 9015, 9430, 9654, 10199, 10549, 11005, 11029, 12166, 12270, 12534, 12935, 13317, 14965, 15655, 16206, 16887),
  from three points whose 2-descent images with the torsion images span a group of order 32 (as Rank3Cert).
  Points from the box-2000/6000 C search of the blocks (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert

namespace Rank3Cert2
open CongruentPoints5 DescentCert Rank2Cert Rank3Cert

abbrev Pt := Bool × Nat × Nat × Nat

def rows : List (Nat × Pt × Pt × Pt) := [
   (2605, (true, 99405, 1, 31330200), (false, 1805, 1, 79800), (false, 18605, 3, 1945900)),
   (2774, (true, 3724, 1, 151620), (false, 475, 1, 59565), (true, 526338, 1, 381848472)),
   (3502, (true, 3698, 1, 72240), (true, 5202, 1, 277440), (true, 449650, 1, 301507920)),
   (4199, (true, 4225, 1, 30420), (false, 3249, 1, 151620), (true, 25857, 1, 4102644)),
   (4669, (true, 14812, 1, 1710786), (true, 10469, 1, 958740), (true, 31581, 1, 5550600)),
   (4895, (false, 55, 1, 36300), (false, 4356, 1, 147378), (true, 42025, 2, 7622925)),
   (6286, (false, 14, 1, 23520), (true, 7168, 1, 291648), (true, 45486, 1, 9607920)),
   (6671, (false, 5103, 1, 306936), (true, 271663, 1, 141551592), (false, 99225, 13, 353752560)),
   (7230, (false, 30, 1, 39600), (true, 7350, 1, 113400), (false, 3600, 1, 376200)),
   (7766, (false, 6875, 1, 299475), (true, 11638, 1, 935088), (true, 288684, 1, 155051820)),
   (8005, (false, 400, 1, 159900), (false, 6084, 17, 180448086), (false, 10765124, 1593, 66650336319574)),
   (9015, (false, 3600, 1, 495900), (false, 1815, 1, 376200), (false, 36015, 2, 341775)),
   (9430, (true, 23805, 1, 3372375), (true, 77326, 1, 21341976), (true, 523529, 2, 377816517)),
   (9654, (true, 16854, 1, 1793520), (false, 5046, 1, 584640), (true, 732108, 1, 626361372)),
   (10199, (true, 24649, 1, 3523080), (true, 35287, 1, 6345696), (true, 20727, 1, 2597784)),
   (10549, (true, 54208, 1, 12379752), (true, 24299, 1, 3412200), (false, 13475, 3, 10909360)),
   (11005, (true, 11045, 1, 98700), (true, 23805, 1, 3256800), (true, 625084, 1, 494128902)),
   (11029, (false, 4100, 1, 655590), (false, 6724, 5, 22602726), (true, 9722946025, 904, 359606279780085)),
   (12166, (false, 308, 1, 213444), (true, 19602, 1, 2151864), (true, 42284, 1, 8327220)),
   (12270, (false, 3600, 1, 703800), (true, 18150, 1, 1801800), (false, 5070, 1, 795600)),
   (12534, (false, 4107, 1, 758907), (true, 41334, 1, 8007840), (false, 2166, 1, 574560)),
   (12935, (true, 88985, 1, 26262600), (true, 133225, 3, 23644700), (true, 2640625, 8, 4074695625)),
   (13317, (true, 52992, 1, 11807280), (true, 931225, 4, 874792765), (false, 43125, 7, 135212400)),
   (14965, (false, 164, 1, 191634), (false, 4356, 1, 944922), (true, 284089, 4, 81489837)),
   (15655, (true, 70225, 2, 8423025), (false, 19375, 2, 8288625), (true, 13965169, 26, 34051988703)),
   (16206, (false, 219, 1, 239805), (true, 16428, 1, 344988), (false, 15123, 1, 716319)),
   (16887, (false, 900, 1, 505890), (false, 24336, 5, 65749788), (true, 6716775, 7, 17275092120))]

def onRow (r : Nat × Pt × Pt × Pt) : Bool :=
  [r.2.1, r.2.2.1, r.2.2.2].all (fun p => onC r.1 p.1 p.2.1 p.2.2.1 p.2.2.2)

def indepRow3 (r : Nat × Pt × Pt × Pt) : Bool :=
  let a := img r.1 r.2.1; let b := img r.1 r.2.2.1; let c := img r.1 r.2.2.2
  [a, b, c, mul2 a b, mul2 a c, mul2 b c, mul2 (mul2 a b) c].all (nontriv r.1)

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 27 := rfl

end Rank3Cert2

#print axioms Rank3Cert2.on_curve
#print axioms Rank3Cert2.indep
#print axioms Rank3Cert2.count
