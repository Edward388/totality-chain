/-
  lib/TlatUpSatake2.lean — T46 shared library: the classical form (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpSatake.up_satake.
    classical_up_satake   T_{p^k} g = λ_k g for all k ⇒ F_{U_{p^(k+1)} g} = λ_{k+1} F_g − λ_k F_{B_p g}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpSatake
import lib.TlatClassical

namespace LibTlatUpSatake2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatUpSatake LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_up_satake (q Nl : Nat) (hp : LibPrimePow.Prime (q + 2)) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (e : Nat → Nat) (he : ∀ k, e k + 1 = (q + 2) ^ k) (g : V × V → V)
    (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (c : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (lam : Nat → V) (hl : ∀ k ω, Tlat K (e k) g ω = K.mul (lam k) (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul (lam 1) (g ω)) (k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ (k + 1)) g) s
      = K.add (K.mul (lam (k + 1)) (Fz K g s)) (K.neg (K.mul (lam k) (Fz K (Bd K (q + 2) g) s))) :=
  up_satake K q Nl hp hP e he g hg c hc lam hl hT k (s, K.one)
end

end LibTlatUpSatake2

#print axioms LibTlatUpSatake2.classical_up_satake
