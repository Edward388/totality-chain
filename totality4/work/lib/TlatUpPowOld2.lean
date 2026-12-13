/-
  lib/TlatUpPowOld2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpPowOld.
    classical_up_stab_pow   F_{U_{p^k} g_α} = α^k F_{g_α}
    classical_uq_pow_g      (α − β) F_{U_{p^k} g} = α^k F_{g_α} − β^k F_{g_β}
    classical_uq_pow_bg     (α − β) F_{U_{p^k} B_p g} = β α^k F_{g_α} − α β^k F_{g_β}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPowOld
import lib.TlatClassical

namespace LibTlatUpPowOld2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatUpPowOld LibTlatClassical LibHeckePPs

section
variable {V : Type} (K : CRing V)

theorem classical_up_stab_pow (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ k) (stab K q α g)) s = K.mul (LibTlatUpPow.pw K α k) (Fz K (stab K q α g) s) :=
  up_stab_pow K q hP N g hg c a α hc hT hα k (s, K.one)

theorem classical_uq_pow_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (s : V) :
    K.mul (K.add α (K.neg β)) (Fz K (Uq K ((q + 2) ^ k) g) s)
      = K.add (K.mul (LibTlatUpPow.pw K α k) (Fz K (stab K q α g) s))
          (K.neg (K.mul (LibTlatUpPow.pw K β k) (Fz K (stab K q β g) s))) :=
  uq_pow_g K q hP N g hg c a α β hc hT hα hβ k (s, K.one)

theorem classical_uq_pow_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (s : V) :
    K.mul (K.add α (K.neg β)) (Fz K (Uq K ((q + 2) ^ k) (Bd K (q + 2) g)) s)
      = K.add (K.mul (K.mul β (LibTlatUpPow.pw K α k)) (Fz K (stab K q α g) s))
          (K.neg (K.mul (K.mul α (LibTlatUpPow.pw K β k)) (Fz K (stab K q β g) s))) :=
  uq_pow_bg K q hP N g hg c a α β hc hT hα hβ k (s, K.one)
end

end LibTlatUpPowOld2

#print axioms LibTlatUpPowOld2.classical_up_stab_pow
#print axioms LibTlatUpPowOld2.classical_uq_pow_g
#print axioms LibTlatUpPowOld2.classical_uq_pow_bg
