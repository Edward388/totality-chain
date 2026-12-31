/-
  lang/SCBFourMmComp — SC_MAP step S11-B6 (Fourier route): the isogeny pullbacks form a monoid action. On coefficient
  vectors (mmA of lang/SCBFourMm)
      [c]^* [c']^* = [c c']^*,     [1]^* = id                                                       (mm_comp, mm_one)
  so with lang/SCBFourMmInv the Fourier map F intertwines the multiplicative monoid {[c]^*} with c ↦ c^(2g) [c^(−1)]^*;
  the compatibility used to move an algebraic representative of F along isogenies (B6 itself stays open).
    mm_comp, mm_one
  Lean 4 core plus lang/SCBFourMmInv; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourMmInv

namespace SCBFourMmComp

open DetChain LibRing SCBExtMul SCBExtMm SCBFourMm SCBFourMmInv

section
variable {R : Type} (K : CRing R)

/-- **[c]^* [c']^* = [c c']^*.** -/
theorem mm_comp (c c' : R) (f : List Nat → R) (s : List Nat) : mmA K c (mmA K c' f) s = mmA K (K.mul c c') f s := by
  show K.mul (cpw K c (D s)) (K.mul (cpw K c' (D s)) (f s)) = K.mul (cpw K (K.mul c c') (D s)) (f s)
  rw [cpw_mul K c c' (D s)]
  lib_ring

/-- **[1]^* = id.** -/
theorem mm_one (f : List Nat → R) (s : List Nat) : mmA K K.one f s = f s := by
  show K.mul (cpw K K.one (D s)) (f s) = f s
  rw [one_cpw K (D s)]
  lib_ring

end

end SCBFourMmComp

#print axioms SCBFourMmComp.mm_comp
#print axioms SCBFourMmComp.mm_one
