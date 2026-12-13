/-
  lib/TlatStab2p.lean — T46 shared library: double stabilisation at two primes p = q + 2 and l = r + 2.
  For g Gamma_0(N)-invariant (N = Nl), T_p g = a g, T_l g = a' g, g(p ω) = c g(ω), g(l ω) = c' g(ω), α a root of
  X² − a X + p c and α' a root of X² − a' X + l c', the function
      H = (g_α^{(p)})_{α'}^{(l)}
  satisfies U_p H = α H and U_l H = α' H.
    g0_sub        Gamma_0(N d) ⊆ Gamma_0(N)
    stab_G0       g_α^{(p)} is Gamma_0(N p)-invariant
    stab2_up_l    U_l H = α' H
    stab2_up_p    U_p H = α H
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStabL
import lib.TlatStabTn

namespace LibTlatStab2p
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatStab LibTlatStabTn LibTlatStabL LibTlatOldTn LibCRTList

theorem g0_sub (Nl d : Nat) (γ : M2 Int) (h : G0 Z ((Nl * d : Nat) : Int) γ) : G0 Z (Nl : Int) γ := by
  obtain ⟨k, hk⟩ := h.2
  exact ⟨h.1, ⟨Z.mul (d : Int) k, by rw [hk]; show Z.mul (Z.mul (Nl : Int) (d : Int)) k = _; lib_ring⟩⟩

section
variable {V : Type} (K : CRing V)

theorem stab_G0 (q Nl : Nat) (α : V) (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (γ : M2 Int) (hγ : G0 Z ((Nl * (q + 2) : Nat) : Int) γ) (ω : V × V) :
    stab K q α g (actC K γ ω) = stab K q α g ω := by
  unfold stab
  rw [hg γ (g0_sub Nl (q + 2) γ hγ) ω, bd_G0 K Nl (q + 2) g hg γ hγ ω]

/-- **U_l on the double stabilisation.** -/
theorem stab2_up_l (q r Nl : Nat) (hPl : ∀ d, d ∣ r + 2 → d = 1 ∨ d = r + 2) (hcp : cop (q + 2) (r + 1 + 1))
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a' c' : V) (hc' : ∀ ω, g (scl K (castZ K ((r + 2 : Nat) : Int)) ω) = K.mul c' (g ω))
    (hT' : ∀ ω, Tlat K (r + 1) g ω = K.mul a' (g ω))
    (hα' : K.add (K.add (K.mul α' α') (K.neg (K.mul a' α'))) (K.mul (castZ K ((r + 2 : Nat) : Int)) c') = K.zero)
    (ω : V × V) :
    Up K r (stab K r α' (stab K q α g)) ω = K.mul α' (stab K r α' (stab K q α g) ω) :=
  up_stab K r hPl ((Nl * (q + 2) : Nat) : Int) (stab K q α g) (stab_G0 K q Nl α g hg) c' a' α'
    (stab_homog K q α _ c' g hc') (tn_stab_eig K q (r + 1) hcp (Nl : Int) α a' g hg hT') hα' ω

/-- **U_p on the double stabilisation.** -/
theorem stab2_up_p (q r Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (a'' s : Int)
    (hd : Z.add (Z.mul ((r + 2 : Nat) : Int) a'') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a c : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (ω : V × V) :
    Up K q (stab K r α' (stab K q α g)) ω = K.mul α (stab K r α' (stab K q α g) ω) := by
  rw [up_stab_l K r q a'' s hd α' (stab K q α g)
    (fun t ω' => stab_G0 K q Nl α g hg _ (e12_G0 _ t) ω') ω,
    stab_ext K r α' _ (fun w => K.mul α (stab K q α g w)) (fun w => up_stab K q hP (Nl : Int) g hg c a α hc hT hα w) ω,
    stab_smul]
end

end LibTlatStab2p

#print axioms LibTlatStab2p.g0_sub
#print axioms LibTlatStab2p.stab_G0
#print axioms LibTlatStab2p.stab2_up_l
#print axioms LibTlatStab2p.stab2_up_p
