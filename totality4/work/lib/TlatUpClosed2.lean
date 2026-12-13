/-
  lib/TlatUpClosed2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpClosed.
    classical_uq_closed_g    F_{U_{p^k} g} = t_{k+1} F_g − t_k F_{B_p g}
    classical_uq_closed_bg   F_{U_{p^(k+1)} B_p g} = pc (t_{k+1} F_g − t_k F_{B_p g})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpClosed
import lib.TlatClassical

namespace LibTlatUpClosed2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatUpClosed LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_uq_closed_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ k) g) s
      = K.add (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)) (Fz K g s))
          (K.neg (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) k) (Fz K (Bd K (q + 2) g) s))) :=
  uq_closed_g K q hP N g hg c a hc hT k (s, K.one)

theorem classical_uq_closed_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ (k + 1)) (Bd K (q + 2) g)) s
      = K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c)
          (K.add (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)) (Fz K g s))
            (K.neg (K.mul (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) k) (Fz K (Bd K (q + 2) g) s)))) :=
  uq_closed_bg K q hP N g hg c a hc hT k (s, K.one)
end

end LibTlatUpClosed2

#print axioms LibTlatUpClosed2.classical_uq_closed_g
#print axioms LibTlatUpClosed2.classical_uq_closed_bg
