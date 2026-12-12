/-
  hodge/FamComposite.lean — T41 cycle 1183 (after G749): primality is needed for the indecomposability of F_p.
  For p = 87 = 3·29 (p ≡ 3 mod 14, i₀ = 31, x₀ = 5) the family member F_87 at m = 1218 is balanced (FamBal) but splits
  into two balanced parts: S = the 31 elements sharing a factor with 87 (including the moved element 957) and the 56
  elements prime to 87:
    f87_split   bal 1218 S = true ∧ bal 1218 T = true      (rfl)
  (contrast FamIndec3.fam_indec for prime p).

  Lean 4 core plus hodge/Indecomp (bal), rfl.
-/
import hodge.Indecomp

namespace FamComposite
open Indecomp

set_option maxRecDepth 100000 in
theorem f87_split : bal 1218 [15, 29, 57, 99, 141, 183, 225, 267, 309, 351, 393, 957, 477, 519, 561, 603, 645, 687, 729, 771, 813, 841, 855, 897, 939, 981, 1023, 1065, 1107, 1149, 1191] = true ∧
    bal 1218 [1, 43, 71, 85, 113, 127, 155, 169, 197, 211, 239, 253, 281, 295, 323, 337, 365, 379, 407, 421, 449, 463, 491, 505, 533, 547, 575, 589, 617, 631, 659, 673, 701, 715, 743, 757, 785, 799, 827, 869, 883, 911, 925, 953, 967, 995, 1009, 1037, 1051, 1079, 1093, 1121, 1135, 1163, 1177, 1205] = true := ⟨rfl, rfl⟩

end FamComposite

#print axioms FamComposite.f87_split
