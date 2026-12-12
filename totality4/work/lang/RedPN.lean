/-
  lang/RedPN — T49/T54 (step 5): **reduction ℤ/p^N → ℤ/p² is compatible with the Teichmüller characters**.
  ℤ/(M + 1) with M + 1 = p²·k₂ (ℤ/p² = Zp (J₂ + 1), J₂ + 2 = p²), r = RedP2.red J₂ M:
    r_lift        r(lift_N x) = lift_2 x
    r_pw          r(a^n) = r(a)^n
    teich_stable  lift_2(x)^(p^j·p) = lift_2(x)^p      (the mod-p² Teichmüller lift is stable under p-th powers)
    r_psiN        r(ψ_N(x)) = ψ_2(x)                      (TeichN.psiN with N' + 1, TeichChar.psi)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.TeichN

namespace RedPN

open ZMod YMChain FiniteRecChain Frobenius

variable (J J₂ M k₂ : Nat) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂) (hM₂ : J₂ + 1 + 1 = (J + 1 + 1) * (J + 1 + 1))

include hk₂ in
theorem r_lift (x : Zp (J + 1)) : RedP2.red J₂ M (TeichChar.lift J M x) = TeichChar.lift J (J₂ + 1) x :=
  Subtype.ext (RedP2.mdmd J₂ M k₂ hk₂ x.val)

include hk₂ in
theorem r_pw (a : Zp M) (n : Nat) : RedP2.red J₂ M (pw (ring M) a n) = pw (ring (J₂ + 1)) (RedP2.red J₂ M a) n :=
  TeichRoot.map_pw (ring M) (ring (J₂ + 1)) (RedP2.red J₂ M) (RedP2.red_mul J₂ M k₂ hk₂) (RedP2.red_one J₂ M k₂ hk₂) a n

include hM₂ in
/-- **lift(x)^(p^(j+1)) = lift(x)^p in ℤ/p²**. -/
theorem teich_stable (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (x : Zp (J + 1)) :
    ∀ j, pw (ring (J₂ + 1)) (TeichChar.lift J (J₂ + 1) x) ((J + 1 + 1) ^ j * (J + 1 + 1)) =
      pw (ring (J₂ + 1)) (TeichChar.lift J (J₂ + 1) x) (J + 1 + 1)
  | 0 => by
    show pw (ring (J₂ + 1)) _ (1 * (J + 1 + 1)) = _
    rw [show 1 * (J + 1 + 1) = J + 1 + 1 by lib_nat]
  | j + 1 => by
    have h1 : ∀ y : Zp (J₂ + 1), pw (ring (J₂ + 1)) y 1 = y := fun y => by
      show (ring (J₂ + 1)).mul (ring (J₂ + 1)).one y = y; lib_ring
    have hf := TeichChar.psi_pw J (J₂ + 1) hM₂ 1 x (J + 1 + 1)
    rw [ZMod.fermat J hpr x] at hf
    unfold TeichChar.psi at hf
    rw [h1] at hf
    rw [show (J + 1 + 1) ^ (j + 1) * (J + 1 + 1) = ((J + 1 + 1) ^ j * (J + 1 + 1)) * (J + 1 + 1) from rfl, ← TwoPower.pwpow,
      teich_stable hpr x j]
    exact hf.symm

include hk₂ hM₂ in
/-- **r(ψ_N(x)) = ψ_2(x)**. -/
theorem r_psiN (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (N' e : Nat) (x : Zp (J + 1)) :
    RedP2.red J₂ M (TeichN.psiN J M (N' + 1) e x) = TeichChar.psi J (J₂ + 1) e x := by
  show RedP2.red J₂ M (pw (ring M) (pw (ring M) (TeichChar.lift J M x) ((J + 1 + 1) ^ N' * (J + 1 + 1))) e) =
    pw (ring (J₂ + 1)) (pw (ring (J₂ + 1)) (TeichChar.lift J (J₂ + 1) x) (J + 1 + 1)) e
  rw [r_pw J₂ M k₂ hk₂, r_pw J₂ M k₂ hk₂, r_lift J J₂ M k₂ hk₂, teich_stable J J₂ hM₂ hpr x N']

end RedPN

#print axioms RedPN.r_lift
#print axioms RedPN.r_pw
#print axioms RedPN.teich_stable
#print axioms RedPN.r_psiN
