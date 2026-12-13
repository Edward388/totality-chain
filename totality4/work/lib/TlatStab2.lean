/-
  lib/TlatStab2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of the
  p-stabilisation results (lib/TlatStab, lib/TlatStabTn).
    classical_up_stab       F_{U_p g_α} = α F_{g_α}
    classical_tr_stab       F_{Tr g_α} = ((p + 1) α − a) F_g
    classical_tn_stab_eig   T_n g = λ g ⇒ F_{T_n g_α} = λ F_{g_α}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStabTn
import lib.TlatClassical

namespace LibTlatStab2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatTrace2 LibTlatStab LibTlatStabTn LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_up_stab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (s : V) : Fz K (Up K q (stab K q α g)) s = K.mul α (Fz K (stab K q α g) s) :=
  up_stab K q hP N g hg c a α hc hT hα (s, K.one)

theorem classical_tr_stab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (a α : V)
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (s : V) :
    Fz K (Tr2 K q (Z.mul N u) (stab K q α g)) s
      = K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) α) (K.neg a)) (Fz K g s) :=
  tr_stab K q hP N u v h1 g hg a α hT (s, K.one)

theorem classical_tn_stab_eig (q n : Nat) (hc : LibCRTList.cop (q + 2) (n + 1)) (N : Int) (α l : V)
    (g : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hl : ∀ ω, Tlat K n g ω = K.mul l (g ω))
    (s : V) : Fz K (Tlat K n (stab K q α g)) s = K.mul l (Fz K (stab K q α g) s) :=
  tn_stab_eig K q n hc N α l g hg hl (s, K.one)
end

end LibTlatStab2

#print axioms LibTlatStab2.classical_up_stab
#print axioms LibTlatStab2.classical_tr_stab
#print axioms LibTlatStab2.classical_tn_stab_eig
