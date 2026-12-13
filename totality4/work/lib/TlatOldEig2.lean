/-
  lib/TlatOldEig2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatOldEig: the U_p-eigenbasis of the oldform span.
    classical_comb_basis   F_{x g + y B_p g} = δ (x + β y) F_{g_α} − δ (x + α y) F_{g_β}
    classical_up_basis     F_{U_p (s g_α + t g_β)} = α s F_{g_α} + β t F_{g_β}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldEig
import lib.TlatClassical

namespace LibTlatOldEig2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatStab LibTlatOldMat LibTlatOldEig LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_comb_basis (q : Nat) (α β δ x y : V) (hδ : K.mul δ (K.add α (K.neg β)) = K.one) (g : V × V → V)
    (s : V) :
    Fz K (comb K q x y g) s = K.add (K.mul (K.mul δ (K.add x (K.mul β y))) (Fz K (stab K q α g) s))
      (K.mul (K.neg (K.mul δ (K.add x (K.mul α y)))) (Fz K (stab K q β g) s)) :=
  comb_basis K q α β δ x y hδ g (s, K.one)

theorem classical_up_basis (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β s t : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (z : V) :
    Fz K (Up K q (fun w => K.add (K.mul s (stab K q α g w)) (K.mul t (stab K q β g w)))) z
      = K.add (K.mul (K.mul α s) (Fz K (stab K q α g) z)) (K.mul (K.mul β t) (Fz K (stab K q β g) z)) :=
  up_basis K q hP N g hg c a α β s t hc hT hα hβ (z, K.one)
end

end LibTlatOldEig2

#print axioms LibTlatOldEig2.classical_comb_basis
#print axioms LibTlatOldEig2.classical_up_basis
