/-
  lang/SCBExtMmL — SC_MAP step B6 on the exterior model (the isogeny pullback and the Lefschetz operator). The class
  ω_i = e_(omI g i) of lang/SCBExtOmega has degree 2, so by lang/SCBExtMm.mm_mul the pullback [c]^* and the cup
  product with ω_i satisfy [c]^*(ω_i e_s) = c^2 ω_i [c]^*(e_s) coefficientwise:
      bmS ω_i s · c^(deg(ω_i s)) = c^2 · bmS ω_i s · c^(deg s)                                          (mm_om)
  i.e. [c]^* L = c^2 L [c]^*: L moves the c^k-eigenspace of [c]^* to the c^(k+2)-eigenspace.
    zeros_valid, omI_valid, mm_om
  Lean 4 core plus lang/SCBExtMm and lang/SCBExtOmega; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMm
import lang.SCBExtOmega

namespace SCBExtMmL

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtOmega SCBExtMm

theorem zeros_valid : ∀ g, Valid g (zeros g)
  | 0 => True.intro
  | g + 1 => And.intro lt_0_4 (zeros_valid g)

theorem omI_valid : ∀ g i, Valid g (omI g i)
  | 0, _ => True.intro
  | g + 1, 0 => And.intro lt_3_4 (zeros_valid g)
  | g + 1, i + 1 => And.intro lt_0_4 (omI_valid g i)

section
variable {R : Type} (K : CRing R)

/-- **[c]^*(ω_i e_s) = c^2 ω_i [c]^*(e_s).** -/
theorem mm_om (c : R) (g i : Nat) (s : List Nat) (hi : i < g) (hs : Valid g s) :
    K.mul (bmS K (omI g i) s) (cpw K c (D (bmL (omI g i) s)))
      = K.mul (K.mul c c) (K.mul (bmS K (omI g i) s) (cpw K c (D s))) := by
  rw [mm_mul K c g (omI g i) s (omI_valid g i) hs, D_omI g i hi]
  show K.mul (bmS K (omI g i) s) (K.mul (K.mul c (K.mul c K.one)) (cpw K c (D s)))
    = K.mul (K.mul c c) (K.mul (bmS K (omI g i) s) (cpw K c (D s)))
  lib_ring

end

end SCBExtMmL

#print axioms SCBExtMmL.zeros_valid
#print axioms SCBExtMmL.omI_valid
#print axioms SCBExtMmL.mm_om
