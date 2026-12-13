/-
  lib/TlatUpPowMix.lean — T46 shared library: U_{p^j l^k} on joint U_p, U_l eigenfunctions, and on the double
  stabilisation H = (g_α^{(p)})_{α'}^{(l)} of lib/TlatStab2p.
    pw_add          λ^(j+k) = λ^j λ^k
    pw_mul          (λ μ)^k = λ^k μ^k
    uq_eig_mix      U_p f = λ f, U_l f = μ f ⇒ U_{p^j l^k} f = λ^j μ^k f
    stab2_upk_p     U_{p^j} H = α^j H
    stab2_upk_l     U_{l^k} H = α'^k H
    stab2_uq_mix    U_{p^j l^k} H = α^j α'^k H
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPow
import lib.TlatStab2p

namespace LibTlatUpPowMix
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatStabTn LibTlatStabL LibTlatOldTn LibCRTList LibTlatUpMul
  LibTlatUpPow LibTlatStab2p

section
variable {V : Type} (K : CRing V)

theorem pw_add (l : V) (j : Nat) : ∀ k, LibTlatUpPow.pw K l (j + k) = K.mul (LibTlatUpPow.pw K l j) (LibTlatUpPow.pw K l k)
  | 0 => by show LibTlatUpPow.pw K l j = K.mul (LibTlatUpPow.pw K l j) K.one; lib_ring
  | k + 1 => by
    show K.mul (LibTlatUpPow.pw K l (j + k)) l = K.mul (LibTlatUpPow.pw K l j) (K.mul (LibTlatUpPow.pw K l k) l)
    rw [pw_add l j k]; lib_ring

theorem pw_mul (l m : V) : ∀ k, LibTlatUpPow.pw K (K.mul l m) k = K.mul (LibTlatUpPow.pw K l k) (LibTlatUpPow.pw K m k)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | k + 1 => by
    show K.mul (LibTlatUpPow.pw K (K.mul l m) k) (K.mul l m) = K.mul (K.mul (LibTlatUpPow.pw K l k) l) (K.mul (LibTlatUpPow.pw K m k) m)
    rw [pw_mul l m k]; lib_ring

/-- **Joint eigenvalues of U_{p^j l^k}.** -/
theorem uq_eig_mix (p l : Nat) (f : V × V → V) (lam mu : V)
    (hp : ∀ w, Uq K p f w = K.mul lam (f w)) (hl : ∀ w, Uq K l f w = K.mul mu (f w)) (j k : Nat) (ω : V × V) :
    Uq K (p ^ j * l ^ k) f ω = K.mul (K.mul (LibTlatUpPow.pw K lam j) (LibTlatUpPow.pw K mu k)) (f ω) := by
  rw [← uq_mul, LibTlatUpPow.uq_ext K (p ^ j) _ (fun w => K.mul (LibTlatUpPow.pw K mu k) (f w)) (fun w => iter_eig K l f mu hl k w),
    uq_smul, iter_eig K p f lam hp j ω]
  lib_ring

/-- **U_{p^j} on the double stabilisation.** -/
theorem stab2_upk_p (q r Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (a'' s : Int)
    (hd : Z.add (Z.mul ((r + 2 : Nat) : Int) a'') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a c : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (j : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ j) (stab K r α' (stab K q α g)) ω = K.mul (LibTlatUpPow.pw K α j) (stab K r α' (stab K q α g) ω) :=
  iter_eig K (q + 2) _ α (fun w => stab2_up_p K q r Nl hP a'' s hd g hg α α' a c hc hT hα w) j ω

/-- **U_{l^k} on the double stabilisation.** -/
theorem stab2_upk_l (q r Nl : Nat) (hPl : ∀ d, d ∣ r + 2 → d = 1 ∨ d = r + 2) (hcp : cop (q + 2) (r + 1 + 1))
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a' c' : V) (hc' : ∀ ω, g (scl K (castZ K ((r + 2 : Nat) : Int)) ω) = K.mul c' (g ω))
    (hT' : ∀ ω, Tlat K (r + 1) g ω = K.mul a' (g ω))
    (hα' : K.add (K.add (K.mul α' α') (K.neg (K.mul a' α'))) (K.mul (castZ K ((r + 2 : Nat) : Int)) c') = K.zero)
    (k : Nat) (ω : V × V) :
    Uq K ((r + 2) ^ k) (stab K r α' (stab K q α g)) ω = K.mul (LibTlatUpPow.pw K α' k) (stab K r α' (stab K q α g) ω) :=
  iter_eig K (r + 2) _ α' (fun w => stab2_up_l K q r Nl hPl hcp g hg α α' a' c' hc' hT' hα' w) k ω

/-- **U_{p^j l^k} on the double stabilisation: eigenvalue α^j α'^k.** -/
theorem stab2_uq_mix (q r Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2)
    (hPl : ∀ d, d ∣ r + 2 → d = 1 ∨ d = r + 2) (hcp : cop (q + 2) (r + 1 + 1)) (a'' s : Int)
    (hd : Z.add (Z.mul ((r + 2 : Nat) : Int) a'') (Z.neg (Z.mul ((q + 2 : Nat) : Int) s)) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω)
    (α α' a c a' c' : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hc' : ∀ ω, g (scl K (castZ K ((r + 2 : Nat) : Int)) ω) = K.mul c' (g ω))
    (hT' : ∀ ω, Tlat K (r + 1) g ω = K.mul a' (g ω))
    (hα' : K.add (K.add (K.mul α' α') (K.neg (K.mul a' α'))) (K.mul (castZ K ((r + 2 : Nat) : Int)) c') = K.zero)
    (j k : Nat) (ω : V × V) :
    Uq K ((q + 2) ^ j * (r + 2) ^ k) (stab K r α' (stab K q α g)) ω
      = K.mul (K.mul (LibTlatUpPow.pw K α j) (LibTlatUpPow.pw K α' k)) (stab K r α' (stab K q α g) ω) :=
  uq_eig_mix K (q + 2) (r + 2) _ α α'
    (fun w => stab2_up_p K q r Nl hP a'' s hd g hg α α' a c hc hT hα w)
    (fun w => stab2_up_l K q r Nl hPl hcp g hg α α' a' c' hc' hT' hα' w) j k ω
end

end LibTlatUpPowMix

#print axioms LibTlatUpPowMix.pw_add
#print axioms LibTlatUpPowMix.pw_mul
#print axioms LibTlatUpPowMix.uq_eig_mix
#print axioms LibTlatUpPowMix.stab2_upk_p
#print axioms LibTlatUpPowMix.stab2_upk_l
#print axioms LibTlatUpPowMix.stab2_uq_mix
