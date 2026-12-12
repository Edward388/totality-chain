/-
  lib/TlatEig.lean — T46 shared library: consequences of commutativity for Hecke eigenfunctions on lattice functions
  invariant under the translations T^b.
    eigen_mul_T     gcd(m, n) = 1, T_k f = λ_k f for k = m, n, mn ⇒ λ_mn f = λ_m λ_n f (only T^b-invariance needed)
    eigen_space     T_n f = λ f ⇒ T_n (T_m f) = λ T_m f            (Hecke operators preserve eigenspaces)
    eigen_space_G0  the same for Gamma_0(N)-invariant f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatCommAll

namespace LibTlatEig
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibTlatLin LibCRTList

variable {V : Type} (K : CRing V)

theorem eigen_mul_T (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1) (hc : cop (m' + 1) (n' + 1))
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
    (lm ln lmn : V) (hm : ∀ w, Tlat K m' f w = K.mul lm (f w)) (hn : ∀ w, Tlat K n' f w = K.mul ln (f w))
    (hmn : ∀ w, Tlat K N' f w = K.mul lmn (f w)) (ω : V × V) :
    K.mul lmn (f ω) = K.mul (K.mul lm ln) (f ω) := by
  rw [← hmn, ← LibHeckeMul.hecke_mul_T K m' n' N' hN hc f hfT ω, tlat_ext K m' _ _ hn, tlat_smul, hm]
  lib_ring

/-- **Hecke operators preserve the eigenspaces of each other.** -/
theorem eigen_space (m' n' : Nat) (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
    (l : V) (hn : ∀ w, Tlat K n' f w = K.mul l (f w)) (ω : V × V) :
    Tlat K n' (fun w => Tlat K m' f w) ω = K.mul l (Tlat K m' f ω) := by
  rw [LibTlatCommAll.comm_all K (n' + 1) n' (Nat.le_refl _) m' f hfT ω, tlat_ext K m' _ _ hn, tlat_smul]

theorem eigen_space_G0 (Nl m' n' : Nat) (f : V × V → V)
    (hf : ∀ γ, LibGamma0.G0 LibSL2Z.Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (l : V) (hn : ∀ w, Tlat K n' f w = K.mul l (f w)) (ω : V × V) :
    Tlat K n' (fun w => Tlat K m' f w) ω = K.mul l (Tlat K m' f ω) :=
  eigen_space K m' n' f (fun b ω => hf _ (LibGamma0.g0_e12 LibSL2Z.Z (Nl : Int) b) ω) l hn ω

end LibTlatEig

#print axioms LibTlatEig.eigen_mul_T
#print axioms LibTlatEig.eigen_space
#print axioms LibTlatEig.eigen_space_G0
