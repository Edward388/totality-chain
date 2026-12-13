/-
  lib/TlatUpRec2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpRec.
    classical_uq_rec_g          F_{U_{p^(k+2)} g} = a F_{U_{p^(k+1)} g} − pc F_{U_{p^k} g}
    classical_uq_rec_bg         the same for B_p g
    classical_uq_pow_g_closed   (α − β) F_{U_{p^k} g} = (α^(k+1) − β^(k+1)) F_g − (α^k − β^k) F_{B_p g}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpRec
import lib.TlatClassical

namespace LibTlatUpRec2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatUpRec LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_uq_rec_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ (k + 2)) g) s = K.add (K.mul a (Fz K (Uq K ((q + 2) ^ (k + 1)) g) s))
      (K.neg (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Fz K (Uq K ((q + 2) ^ k) g) s))) :=
  uq_rec_g K q hP N g hg c a hc hT k (s, K.one)

theorem classical_uq_rec_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ (k + 2)) (Bd K (q + 2) g)) s
      = K.add (K.mul a (Fz K (Uq K ((q + 2) ^ (k + 1)) (Bd K (q + 2) g)) s))
          (K.neg (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Fz K (Uq K ((q + 2) ^ k) (Bd K (q + 2) g)) s))) :=
  uq_rec_bg K q hP N g hg c a hc hT k (s, K.one)

theorem classical_uq_pow_g_closed (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (k : Nat) (s : V) :
    K.mul (K.add α (K.neg β)) (Fz K (Uq K ((q + 2) ^ k) g) s)
      = K.add (K.mul (K.add (LibTlatUpPow.pw K α (k + 1)) (K.neg (LibTlatUpPow.pw K β (k + 1)))) (Fz K g s))
          (K.neg (K.mul (K.add (LibTlatUpPow.pw K α k) (K.neg (LibTlatUpPow.pw K β k))) (Fz K (Bd K (q + 2) g) s))) :=
  uq_pow_g_closed K q hP N g hg c a α β hc hT hα hβ k (s, K.one)
end

end LibTlatUpRec2

#print axioms LibTlatUpRec2.classical_uq_rec_g
#print axioms LibTlatUpRec2.classical_uq_rec_bg
#print axioms LibTlatUpRec2.classical_uq_pow_g_closed
