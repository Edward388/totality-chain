/-
  bsd/Rank2Cert276.lean — T39 cycle 646 (goal G358): rank ≥ 2 for 7 of the 10 congruent curves in 55801–56000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert276
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (55801, (false, 469409, 3, 122309560), (true, 254370601, 57, 2845707342560)),
   (55859, (true, 803119155173449, 119892, 503786614059967208005), (false, 1162834067, 191, 57065021524728)),
   (55913, (true, 1590121, 5, 955843044), (false, 17408, 3, 66354400)),
   (55946, (true, 11943404, 7, 40173507660), (true, 668619625333, 2983, 364972514348315643)),
   (55970, (false, 334080, 11, 3909640800), (true, 6999832225, 6, 585640938841775)),
   (55986, (true, 74629338, 19, 620617574808), (false, 709838, 7, 2232579824)),
   (55993, (true, 613312, 3, 273763000), (true, 423907126890025, 40067, 8529346362297982634820))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert276

#print axioms Rank2Cert276.on_curve
#print axioms Rank2Cert276.indep
#print axioms Rank2Cert276.count
