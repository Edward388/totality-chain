/-
  lib/TlatUpPow2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpPow.
    classical_iter_eig     U_p f = λ f ⇒ F_{U_{p^k} f} = λ^k F_f
    classical_uq_pow_add   F_{U_{p^j} U_{p^k} f} = F_{U_{p^(j+k)} f}
    classical_tn_uq        F_{U_m T_n f} = F_{T_n U_m f}   ((n + 1, m) = 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPow
import lib.TlatClassical

namespace LibTlatUpPow2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibTlatUp2 LibTlatUpPow
  LibTlatClassical LibCRTList

section
variable {V : Type} (K : CRing V)

theorem classical_iter_eig (p : Nat) (f : V × V → V) (l : V) (hl : ∀ w, Uq K p f w = K.mul l (f w)) (k : Nat) (s : V) :
    Fz K (Uq K (p ^ k) f) s = K.mul (LibTlatUpPow.pw K l k) (Fz K f s) :=
  iter_eig K p f l hl k (s, K.one)

theorem classical_uq_pow_add (p j k : Nat) (f : V × V → V) (s : V) :
    Fz K (Uq K (p ^ j) (Uq K (p ^ k) f)) s = Fz K (Uq K (p ^ (j + k)) f) s :=
  uq_pow_add K p j k f (s, K.one)

theorem classical_tn_uq (q n : Nat) (hc : cop (n + 1) (q + 2)) (M : Int) (f : V × V → V)
    (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω) (s : V) :
    Fz K (Uq K (q + 2) (Tlat K n f)) s = Fz K (Tlat K n (Uq K (q + 2) f)) s :=
  tn_uq K q n hc M f hf (s, K.one)
end

end LibTlatUpPow2

#print axioms LibTlatUpPow2.classical_iter_eig
#print axioms LibTlatUpPow2.classical_uq_pow_add
#print axioms LibTlatUpPow2.classical_tn_uq
