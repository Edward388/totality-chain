/-
  lib/TlatStab2Tn.lean — T46 shared library: T_n on the double stabilisation H = (g_α^{(p)})_{α'}^{(l)}
  (lib/TlatStab2p), T_n against U_{p^j l^k}, and the Hecke recurrence of the U_{p^k} eigenvalues.
    stab2_tn        (p, n + 1) = (l, n + 1) = 1, T_n g = λ g ⇒ T_n H = λ H
    cop_pow_mul     (m, p) = (m, l) = 1 ⇒ (m, p^j l^k) = 1
    tn_uq_mix       p^j l^k = q' + 2, (n + 1, p) = (n + 1, l) = 1 ⇒ U_{p^j l^k} T_n f = T_n U_{p^j l^k} f
    pw_rec          α² − a α + p c = 0 ⇒ α^(k+2) = a α^(k+1) − p c α^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpPowMix
import lib.TlatSatake

namespace LibTlatStab2Tn
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatUp2 LibTlatStab LibTlatStabTn LibTlatStabL LibTlatOldTn LibCRTList LibTlatUpMul
  LibTlatUpPow LibTlatStab2p LibTlatUpPowMix

theorem cop_pow_mul {m p l : Nat} (hp : cop m p) (hl : cop m l) (j k : Nat) : cop m (p ^ j * l ^ k) :=
  cop_mul (LibTlatSatake.cop_pow hp j) (LibTlatSatake.cop_pow hl k)

section
variable {V : Type} (K : CRing V)

/-- **T_n on the double stabilisation.** -/
theorem stab2_tn (q r n Nl : Nat) (hcp : cop (q + 2) (n + 1)) (hcl : cop (r + 2) (n + 1))
    (g : V × V → V) (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω) (α α' lam : V)
    (hT : ∀ ω, Tlat K n g ω = K.mul lam (g ω)) (ω : V × V) :
    Tlat K n (stab K r α' (stab K q α g)) ω = K.mul lam (stab K r α' (stab K q α g) ω) :=
  tn_stab_eig K r n hcl ((Nl * (q + 2) : Nat) : Int) α' lam (stab K q α g) (stab_G0 K q Nl α g hg)
    (fun w => tn_stab_eig K q n hcp (Nl : Int) α lam g hg hT w) ω

/-- **T_n commutes with U_{p^j l^k}.** -/
theorem tn_uq_mix (p l j k q' n : Nat) (hm : p ^ j * l ^ k = q' + 2) (hp : cop (n + 1) p) (hl : cop (n + 1) l)
    (M : Int) (f : V × V → V) (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Uq K (p ^ j * l ^ k) (Tlat K n f) ω = Tlat K n (Uq K (p ^ j * l ^ k) f) ω := by
  have hc : cop (n + 1) (q' + 2) := hm ▸ cop_pow_mul hp hl j k
  rw [hm]; exact tn_uq K q' n hc M f hf ω

/-- **Hecke recurrence of the powers of a root.** -/
theorem pw_rec (α a pc : V) (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) pc = K.zero) (k : Nat) :
    LibTlatUpPow.pw K α (k + 2)
      = K.add (K.mul a (LibTlatUpPow.pw K α (k + 1))) (K.neg (K.mul pc (LibTlatUpPow.pw K α k))) := by
  show K.mul (K.mul (LibTlatUpPow.pw K α k) α) α
      = K.add (K.mul a (K.mul (LibTlatUpPow.pw K α k) α)) (K.neg (K.mul pc (LibTlatUpPow.pw K α k)))
  have e : K.mul (K.mul (LibTlatUpPow.pw K α k) α) α
      = K.add (K.mul (LibTlatUpPow.pw K α k) (K.add (K.add (K.mul α α) (K.neg (K.mul a α))) pc))
          (K.add (K.mul a (K.mul (LibTlatUpPow.pw K α k) α)) (K.neg (K.mul pc (LibTlatUpPow.pw K α k)))) := by
    lib_ring
  rw [e, hα]; lib_ring
end

end LibTlatStab2Tn

#print axioms LibTlatStab2Tn.cop_pow_mul
#print axioms LibTlatStab2Tn.stab2_tn
#print axioms LibTlatStab2Tn.tn_uq_mix
#print axioms LibTlatStab2Tn.pw_rec
