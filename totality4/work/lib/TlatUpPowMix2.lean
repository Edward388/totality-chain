/-
  lib/TlatUpPowMix2.lean — T46 shared library: the classical forms (F_f(z) = f(z, 1), lib/TlatClassical) of
  lib/TlatUpPowMix.
    classical_uq_eig_mix     U_p f = λ f, U_l f = μ f ⇒ F_{U_{p^j l^k} f} = λ^j μ^k F_f
    classical_stab2_upk_p    F_{U_{p^j} H} = α^j F_H
    classical_stab2_upk_l    F_{U_{l^k} H} = α'^k F_H
    classical_stab2_uq_mix   F_{U_{p^j l^k} H} = α^j α'^k F_H
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPowMix
import lib.TlatClassical

namespace LibTlatUpPowMix2
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatStabTn LibTlatStabL LibTlatOldTn LibCRTList LibTlatUpMul
  LibTlatStab2p LibTlatUpPowMix LibTlatClassical

section
variable {V : Type} (K : CRing V)

theorem classical_uq_eig_mix (p l : Nat) (f : V × V → V) (lam mu : V)
    (hp : ∀ w, Uq K p f w = K.mul lam (f w)) (hl : ∀ w, Uq K l f w = K.mul mu (f w)) (j k : Nat) (s : V) :
    Fz K (Uq K (p ^ j * l ^ k) f) s = K.mul (K.mul (LibTlatUpPow.pw K lam j) (LibTlatUpPow.pw K mu k)) (Fz K f s) :=
  uq_eig_mix K p l f lam mu hp hl j k (s, K.one)

theorem classical_stab2_upk_p (q r Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (a'' s0 : Int)
    (hd : Z.add (Z.mul ((r + 2 : Nat) : Int) a'') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s0)) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a c : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (j : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ j) (stab K r α' (stab K q α g))) s
      = K.mul (LibTlatUpPow.pw K α j) (Fz K (stab K r α' (stab K q α g)) s) :=
  stab2_upk_p K q r Nl hP a'' s0 hd g hg α α' a c hc hT hα j (s, K.one)

theorem classical_stab2_upk_l (q r Nl : Nat) (hPl : ∀ d, d ∣ r + 2 → d = 1 ∨ d = r + 2) (hcp : cop (q + 2) (r + 1 + 1))
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a' c' : V) (hc' : ∀ ω, g (scl K (castZ K ((r + 2 : Nat) : Int)) ω) = K.mul c' (g ω))
    (hT' : ∀ ω, Tlat K (r + 1) g ω = K.mul a' (g ω))
    (hα' : K.add (K.add (K.mul α' α') (K.neg (K.mul a' α'))) (K.mul (castZ K ((r + 2 : Nat) : Int)) c') = K.zero)
    (k : Nat) (s : V) :
    Fz K (Uq K ((r + 2) ^ k) (stab K r α' (stab K q α g))) s
      = K.mul (LibTlatUpPow.pw K α' k) (Fz K (stab K r α' (stab K q α g)) s) :=
  stab2_upk_l K q r Nl hPl hcp g hg α α' a' c' hc' hT' hα' k (s, K.one)

theorem classical_stab2_uq_mix (q r Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (hPl : ∀ d, d ∣ r + 2 → d = 1 ∨ d = r + 2) (hcp : cop (q + 2) (r + 1 + 1)) (a'' s0 : Int)
    (hd : Z.add (Z.mul ((r + 2 : Nat) : Int) a'') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s0)) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a c a' c' : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hc' : ∀ ω, g (scl K (castZ K ((r + 2 : Nat) : Int)) ω) = K.mul c' (g ω))
    (hT' : ∀ ω, Tlat K (r + 1) g ω = K.mul a' (g ω))
    (hα' : K.add (K.add (K.mul α' α') (K.neg (K.mul a' α'))) (K.mul (castZ K ((r + 2 : Nat) : Int)) c') = K.zero)
    (j k : Nat) (s : V) :
    Fz K (Uq K ((q + 2) ^ j * (r + 2) ^ k) (stab K r α' (stab K q α g))) s
      = K.mul (K.mul (LibTlatUpPow.pw K α j) (LibTlatUpPow.pw K α' k)) (Fz K (stab K r α' (stab K q α g)) s) :=
  stab2_uq_mix K q r Nl hP hPl hcp a'' s0 hd g hg α α' a c a' c' hc hT hα hc' hT' hα' j k (s, K.one)
end

end LibTlatUpPowMix2

#print axioms LibTlatUpPowMix2.classical_uq_eig_mix
#print axioms LibTlatUpPowMix2.classical_stab2_upk_p
#print axioms LibTlatUpPowMix2.classical_stab2_upk_l
#print axioms LibTlatUpPowMix2.classical_stab2_uq_mix
