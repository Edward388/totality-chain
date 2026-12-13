/-
  lib/TlatUpPowOld.lean — T46 shared library: U_{p^k} on the p-oldforms g, B_p g of a T_p-eigenfunction g, written
  through the two p-stabilisations g_α, g_β (α, β roots of X² − a X + p c, lib/TlatStab, lib/TlatHeckePoly).
    uq_add          U_n (f1 + f2) = U_n f1 + U_n f2
    uq_neg          U_n (− f) = − U_n f
    uq_sub          U_n (f1 − f2) = U_n f1 − U_n f2
    up_stab_pow     U_{p^k} g_α = α^k g_α
    uq_pow_g        (α − β) U_{p^k} g = α^k g_α − β^k g_β
    uq_pow_bg       (α − β) U_{p^k} (B_p g) = β α^k g_α − α β^k g_β
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPow
import lib.TlatHeckePoly

namespace LibTlatUpPowOld
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatUpPow LibTlatHeckePoly

section
variable {V : Type} (K : CRing V)

theorem uq_add (n : Nat) (f1 f2 : V × V → V) (ω : V × V) :
    Uq K n (fun w => K.add (f1 w) (f2 w)) ω = K.add (Uq K n f1 ω) (Uq K n f2 ω) :=
  sum_add (toSemi K) _ _ (rng n)

theorem uq_neg (n : Nat) (f : V × V → V) (ω : V × V) :
    Uq K n (fun w => K.neg (f w)) ω = K.neg (Uq K n f ω) :=
  sum_neg K _ (rng n)

theorem uq_sub (n : Nat) (f1 f2 : V × V → V) (ω : V × V) :
    Uq K n (fun w => K.add (f1 w) (K.neg (f2 w))) ω = K.add (Uq K n f1 ω) (K.neg (Uq K n f2 ω)) := by
  rw [uq_add, uq_neg]

/-- **U_{p^k} on a p-stabilisation.** -/
theorem up_stab_pow (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ k) (stab K q α g) ω = K.mul (LibTlatUpPow.pw K α k) (stab K q α g ω) :=
  iter_eig K (q + 2) _ α (fun w => up_stab K q hP N g hg c a α hc hT hα w) k ω

/-- **U_{p^k} on the oldform g.** -/
theorem uq_pow_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (ω : V × V) :
    K.mul (K.add α (K.neg β)) (Uq K ((q + 2) ^ k) g ω)
      = K.add (K.mul (LibTlatUpPow.pw K α k) (stab K q α g ω)) (K.neg (K.mul (LibTlatUpPow.pw K β k) (stab K q β g ω))) := by
  rw [← uq_smul, LibTlatUpPow.uq_ext K _ _ (fun w => K.add (stab K q α g w) (K.neg (stab K q β g w)))
      (fun w => (stab_sub K q α β g w).symm),
    uq_sub, up_stab_pow K q hP N g hg c a α hc hT hα, up_stab_pow K q hP N g hg c a β hc hT hβ]

/-- **U_{p^k} on the oldform B_p g.** -/
theorem uq_pow_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (ω : V × V) :
    K.mul (K.add α (K.neg β)) (Uq K ((q + 2) ^ k) (Bd K (q + 2) g) ω)
      = K.add (K.mul (K.mul β (LibTlatUpPow.pw K α k)) (stab K q α g ω))
          (K.neg (K.mul (K.mul α (LibTlatUpPow.pw K β k)) (stab K q β g ω))) := by
  rw [← uq_smul, LibTlatUpPow.uq_ext K _ _
      (fun w => K.add (K.mul β (stab K q α g w)) (K.neg (K.mul α (stab K q β g w))))
      (fun w => (stab_comb K q α β g w).symm),
    uq_sub, uq_smul, uq_smul, up_stab_pow K q hP N g hg c a α hc hT hα, up_stab_pow K q hP N g hg c a β hc hT hβ]
  lib_ring
end

end LibTlatUpPowOld

#print axioms LibTlatUpPowOld.uq_add
#print axioms LibTlatUpPowOld.uq_neg
#print axioms LibTlatUpPowOld.uq_sub
#print axioms LibTlatUpPowOld.up_stab_pow
#print axioms LibTlatUpPowOld.uq_pow_g
#print axioms LibTlatUpPowOld.uq_pow_bg
