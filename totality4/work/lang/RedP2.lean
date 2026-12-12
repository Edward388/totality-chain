/-
  lang/RedP2 — T54, cycle 828 (step 5): **reduction ℤ/(M + 1) → ℤ/p when p | M + 1** (e.g. ℤ/p² → 𝔽_p) is a ring map:
    mdmd                 (a mod (M + 1)) mod p = a mod p
    red, red_add, red_mul, red_zero, red_one
  (with GEval/Teich this gives ι = red ∘ ι₂, the map to R/P_t used by StickVal).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Teich
import lib.Semi

namespace RedP2

open ZMod

variable (J M k : Nat) (hk : M + 1 = (J + 1 + 1) * k)

include hk in
theorem mdmd (a : Nat) : md (J + 1) (md M a) = md (J + 1) a := by
  obtain ⟨q, hq⟩ := md_spec M a
  calc md (J + 1) (md M a) = md (J + 1) (md M a + (q * k) * (J + 1 + 1)) := (md_add_mul (J + 1) (md M a) (q * k)).symm
    _ = md (J + 1) (md M a + q * (M + 1)) := by rw [hk, show q * k * (J + 1 + 1) = q * ((J + 1 + 1) * k) by lib_nat]
    _ = md (J + 1) a := by rw [← hq]

/-- the reduction map. -/
def red (x : Zp M) : Zp (J + 1) := mk (J + 1) x.val

include hk in
theorem red_add (x y : Zp M) : red J M ((ring M).add x y) = (ring (J + 1)).add (red J M x) (red J M y) := Subtype.ext (by
  show md (J + 1) (md M (x.val + y.val)) = md (J + 1) (md (J + 1) x.val + md (J + 1) y.val)
  rw [mdmd J M k hk, ← md_add2])

include hk in
theorem red_mul (x y : Zp M) : red J M ((ring M).mul x y) = (ring (J + 1)).mul (red J M x) (red J M y) := Subtype.ext (by
  show md (J + 1) (md M (x.val * y.val)) = md (J + 1) (md (J + 1) x.val * md (J + 1) y.val)
  rw [mdmd J M k hk, ← md_mul2])

include hk in
theorem red_zero : red J M (ring M).zero = (ring (J + 1)).zero := Subtype.ext (by
  show md (J + 1) (md M 0) = md (J + 1) 0
  rw [mdmd J M k hk])

include hk in
theorem red_one : red J M (ring M).one = (ring (J + 1)).one := Subtype.ext (by
  show md (J + 1) (md M 1) = md (J + 1) 1
  rw [mdmd J M k hk])

end RedP2

#print axioms RedP2.mdmd
#print axioms RedP2.red_add
#print axioms RedP2.red_mul
#print axioms RedP2.red_zero
#print axioms RedP2.red_one
