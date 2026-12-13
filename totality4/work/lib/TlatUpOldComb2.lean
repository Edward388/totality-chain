/-
  lib/TlatUpOldComb2.lean — T46 shared library: the classical form (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpOldComb.uq_closed_comb.
    classical_uq_closed_comb   F_{U_{p^(k+1)} (s g + u B_p g)} = (s t_{k+2} + u pc t_{k+1}) F_g − (s t_{k+1} + u pc t_k) F_{B_p g}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpOldComb
import lib.TlatClassical

namespace LibTlatUpOldComb2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatUpClosed LibTlatUpOldComb LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_uq_closed_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a s u : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (k : Nat) (z : V) :
    Fz K (Uq K ((q + 2) ^ (k + 1)) (fun w => K.add (K.mul s (g w)) (K.mul u (Bd K (q + 2) g w)))) z
      = K.add (K.mul (K.add (K.mul s (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1 + 1)))
              (K.mul u (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)))))
            (Fz K g z))
          (K.neg (K.mul (K.add (K.mul s (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (k + 1)))
              (K.mul u (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (tseq K a (K.mul (castZ K ((q + 2 : Nat) : Int)) c) k))))
            (Fz K (Bd K (q + 2) g) z))) :=
  uq_closed_comb K q hP N g hg c a s u hc hT k (z, K.one)
end

end LibTlatUpOldComb2

#print axioms LibTlatUpOldComb2.classical_uq_closed_comb
