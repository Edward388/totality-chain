/-
  lib/TlatStab2p2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of the
  double stabilisation results (lib/TlatStab2p) and of U_p U_l = U_{pl} (lib/TlatUpMul).
    classical_uq_mul      F_{U_p U_l f} = F_{U_{pl} f}
    classical_stab2       F_{U_l H} = α' F_H and F_{U_p H} = α F_H
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStab2p
import lib.TlatUpMul
import lib.TlatClassical

namespace LibTlatStab2p2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs LibTlatBd
  LibTlatUp LibTlatUp2 LibTlatStab LibTlatStab2p LibTlatUpMul LibTlatClassical LibCRTList

section
variable {V : Type} (K : CRing V)

theorem classical_uq_mul (p l : Nat) (f : V × V → V) (s : V) : Fz K (Uq K p (Uq K l f)) s = Fz K (Uq K (p * l) f) s :=
  uq_mul K p l f (s, K.one)

theorem classical_stab2 (q r Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (hPl : ∀ d, d ∣ r + 2 → d = 1 ∨ d = r + 2) (hcp : cop (q + 2) (r + 1 + 1)) (a'' s' : Int)
    (hd : Z.add (Z.mul ((r + 2 : Nat) : Int) a'') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s')) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a c a' c' : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hc' : ∀ ω, g (scl K (castZ K ((r + 2 : Nat) : Int)) ω) = K.mul c' (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (hT' : ∀ ω, Tlat K (r + 1) g ω = K.mul a' (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hα' : K.add (K.add (K.mul α' α') (K.neg (K.mul a' α'))) (K.mul (castZ K ((r + 2 : Nat) : Int)) c') = K.zero)
    (s : V) :
    Fz K (Up K r (stab K r α' (stab K q α g))) s = K.mul α' (Fz K (stab K r α' (stab K q α g)) s)
      ∧ Fz K (Up K q (stab K r α' (stab K q α g))) s = K.mul α (Fz K (stab K r α' (stab K q α g)) s) :=
  ⟨stab2_up_l K q r Nl hPl hcp g hg α α' a' c' hc' hT' hα' (s, K.one),
   stab2_up_p K q r Nl hP a'' s' hd g hg α α' a c hc hT hα (s, K.one)⟩
end

end LibTlatStab2p2

#print axioms LibTlatStab2p2.classical_uq_mul
#print axioms LibTlatStab2p2.classical_stab2
