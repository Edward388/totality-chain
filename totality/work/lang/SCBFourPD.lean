/-
  lang/SCBFourPD — SC_MAP step S4d on the exterior model, linked to the Fourier route of B6. The digit map φ of the
  signed Fourier map (lang/SCBFourSg) is the Poincaré duality involution σ (lang/SCBExtStar):
      φ = σ                                                                                      (ph_sd, phs_sig)
  so F e_s = ±e_(σ s) is, up to sign, the Poincaré duality isomorphism H^i → H^(2g − i): e_s and F e_s pair to ±top,
  and the pairing value is a unit,
      bmL s (φ s) = top,   bmS s (φ s)^2 = 1                                                     (four_dual_basis)
  (lang/SCBExtPD). Together with lang/SCBExtPDSym the pairing ⟨e_s, F e_s⟩ is (−1)^(deg s)-symmetric.
    ph_sd, phs_sig, four_dual_basis
  Lean 4 core plus lang/SCBFourSg and lang/SCBExtPD; proofs by hand, no axioms.
-/
import lang.SCBFourSg
import lang.SCBExtPD

namespace SCBFourPD

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBFourSg

theorem ph_sd : ∀ d, ph d = sd d
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

/-- **φ = σ.** -/
theorem phs_sig : ∀ s, phs s = sig s
  | [] => rfl
  | d :: t => by
    show ph d :: phs t = sd d :: sig t
    rw [ph_sd d, phs_sig t]

/-- **e_s and its Fourier image pair to ± top with unit value.** -/
theorem four_dual_basis {R : Type} (K : CRing R) (g : Nat) (s : List Nat) (hs : Valid g s) :
    bmL s (phs s) = top g ∧ K.mul (bmS K s (phs s)) (bmS K s (phs s)) = K.one := by
  rw [phs_sig s]
  exact And.intro (pd_list g s hs) (pd_unit K g s hs)

end SCBFourPD

#print axioms SCBFourPD.ph_sd
#print axioms SCBFourPD.phs_sig
#print axioms SCBFourPD.four_dual_basis
