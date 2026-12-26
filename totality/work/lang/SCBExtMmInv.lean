/-
  lang/SCBExtMmInv — SC_MAP step B6 on the exterior model (the isogeny pullback is invertible over a ring where c is).
  For the weights c^(deg s) of the pullback [c] (lang/SCBExtMm):
      1^n = 1                                                                                        (cpw_one)
      c c' = 1  ⇒  c^n c'^n = 1                                                                      (cpw_inv)
  so [c][c'] = [c c'] = [1] = id when c c' = 1: over ℚ the pullback [m] (m ≥ 2) is invertible with inverse [1/m], the
  form needed to transport Λ = σ L σ along isogenies (lang/SCBExtMmSig: [c] σ [c] = c^(2g) σ, so
  [c]^(−1) σ = c^(−2g) σ [c]).
    cpw_one, cpw_inv, mm_sig_inv
  Lean 4 core plus lang/SCBExtMmSig; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMmSig

namespace SCBExtMmInv

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtMm SCBExtDeg SCBExtMmSig

section
variable {R : Type} (K : CRing R)

/-- 1^n = 1. -/
theorem cpw_one : ∀ n, cpw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul K.one (cpw K K.one n) = K.one
    rw [cpw_one n]
    lib_ring

/-- **c c' = 1 ⇒ c^n c'^n = 1.** -/
theorem cpw_inv (c c' : R) (h : K.mul c c' = K.one) (n : Nat) : K.mul (cpw K c n) (cpw K c' n) = K.one := by
  rw [← cpw_mul K c c' n, h, cpw_one K n]

/-- with c c' = 1: c'^(deg σ s) = c^(deg s) c'^(2g), the weight of [c]^(−1) σ against σ [c]. -/
theorem mm_sig_inv (c c' : R) (h : K.mul c c' = K.one) (g : Nat) (s : List Nat) (hs : Valid g s) :
    cpw K c' (D (sig s)) = K.mul (cpw K c (D s)) (cpw K c' (g + g)) := by
  have e1 : cpw K c' (g + g) = K.mul (cpw K c' (D s)) (cpw K c' (D (sig s))) := (mm_sig K c' g s hs).symm
  rw [e1]
  have e2 : K.mul (cpw K c (D s)) (K.mul (cpw K c' (D s)) (cpw K c' (D (sig s))))
      = K.mul (K.mul (cpw K c (D s)) (cpw K c' (D s))) (cpw K c' (D (sig s))) := by lib_ring
  rw [e2, cpw_inv K c c' h (D s)]
  lib_ring

end

end SCBExtMmInv

#print axioms SCBExtMmInv.cpw_one
#print axioms SCBExtMmInv.cpw_inv
#print axioms SCBExtMmInv.mm_sig_inv
