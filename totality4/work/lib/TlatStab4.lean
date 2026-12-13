/-
  lib/TlatStab4.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatStab3: the traces of g_α and g_α ∘ W_p when α + β = a, α β = p c.
    classical_tr_stab_ab   F_{Tr g_α} = (p α − β) F_g,  F_{Tr (g_α ∘ W_p)} = (α² − c) F_g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStab3
import lib.TlatClassical

namespace LibTlatStab4
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatAL LibTlatTrace2 LibTlatStab LibTlatStab3 LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_tr_stab_ab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x' y' z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c α β : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul (K.add α β) (g ω))
    (hb : K.mul (castZ K ((q + 2 : Nat) : Int)) c = K.mul α β) (s : V) :
    Fz K (Tr2 K q (Z.mul N u) (stab K q α g)) s
        = K.mul (K.add (K.mul (castZ K ((q + 2 : Nat) : Int)) α) (K.neg β)) (Fz K g s)
      ∧ Fz K (Tr2 K q (Z.mul N u) (fun ω' => stab K q α g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω'))) s
        = K.mul (K.add (K.mul α α) (K.neg c)) (Fz K g s) :=
  tr_stab_ab K q hP N u v x' y' z w h1 hd g hg c α β hc hT hb (s, K.one)
end

end LibTlatStab4

#print axioms LibTlatStab4.classical_tr_stab_ab
