/-
  lang/SCBExtDec — SC_MAP step S4g route G5 (consequence): the Lefschetz decomposition on the exterior algebra
  Λ^*(Q^(2g)) (the cohomology ring of an abelian variety of dimension g with Kähler class ω = Σ x_i ∧ y_i). Feeding
  the hard Lefschetz surjectivity hl_surj of lang/SCBExtHL into the general decomposition of lang/SCBLefDecR: every
  homogeneous v of weight m ≤ g is a Horner sum
      v = p_0 + L (p_1 + L (p_2 + …))  with p_t primitive of weight m − 2t                  (ext_lef_dec)
  over any commutative ring in which 1, 2, 3, … are invertible.
    ext_lef_dec
  Lean 4 core plus lang/SCBExtHL and lang/SCBLefDecR; proofs by hand, no axioms.
-/
import lang.SCBExtHL
import lang.SCBLefDecR

namespace SCBExtDec

open DetChain LibRing SCBLag SCBStringR SCBExtNat SCBExtHL SCBLefDecR
open SCBEig (ofN)

section
variable {R : Type} (K : CRing R)

/-- **the Lefschetz decomposition of Λ^*(Q^(2g)).** -/
theorem ext_lef_dec (g : Nat) (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one)
    (m k : Nat) (hN : m + k = g) (v : Nat → R) (hv : HomR K (wtN g) m v) :
    Exists fun ps : List (Nat → R) => GoodR K (wtN g) (LN K g) m k ps ∧ ∀ i, v i = lsumR K (LN K g) ps i :=
  lef_dec_allR K (wtN g) g (hbd g) (LN K g) (lin_L K g) (hLw K g) (hl_surj K g inv hinv) m k hN v hv

end

end SCBExtDec

#print axioms SCBExtDec.ext_lef_dec
