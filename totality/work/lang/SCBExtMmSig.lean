/-
  lang/SCBExtMmSig — SC_MAP step B6 on the exterior model (the isogeny pullback against Poincaré duality). The pullback
  [c] : e_s ↦ c^(deg s) e_s of lang/SCBExtMm and the digit involution σ of lang/SCBExtStar satisfy, basis vector by basis
  vector,
      c^(deg s) · c^(deg σ s) = c^(2g)                                                              (mm_sig)
  so [c] σ [c] = c^(2g) σ on Λ^*(R^(2g)): the duality σ carries the weight of [c] on H^i to the weight on H^(2g − i)
  (lang/SCBExtDeg.deg_sig). For c invertible this is [c]^* σ = c^(2g) σ ([c]^*)^(−1), the relation used to transport
  Λ = σ L σ along isogenies.
    mm_sig, mm_sig_comm
  Lean 4 core plus lang/SCBExtMm, lang/SCBExtDeg; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMm
import lang.SCBExtDeg

namespace SCBExtMmSig

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtMm SCBExtDeg

section
variable {R : Type} (K : CRing R)

/-- **c^(deg s) · c^(deg σ s) = c^(2g).** -/
theorem mm_sig (c : R) (g : Nat) (s : List Nat) (h : Valid g s) :
    K.mul (cpw K c (D s)) (cpw K c (D (sig s))) = cpw K c (g + g) := by
  rw [← cpw_add K c (D (sig s)) (D s), deg_sig g s h]

/-- the same with the factors in the other order. -/
theorem mm_sig_comm (c : R) (g : Nat) (s : List Nat) (h : Valid g s) :
    K.mul (cpw K c (D (sig s))) (cpw K c (D s)) = cpw K c (g + g) := by
  have e : K.mul (cpw K c (D (sig s))) (cpw K c (D s)) = K.mul (cpw K c (D s)) (cpw K c (D (sig s))) := by lib_ring
  rw [e, mm_sig K c g s h]

end

end SCBExtMmSig

#print axioms SCBExtMmSig.mm_sig
#print axioms SCBExtMmSig.mm_sig_comm
