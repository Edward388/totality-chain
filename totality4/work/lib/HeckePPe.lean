/-
  lib/HeckePPe.lean — T46 shared library: the Hecke eigenvalue recursion at a prime p = q + 2 (lattice form), and the
  Gamma_0(N) versions of the T_p T_(p^k) recursion.
    eigen_pp         f(p ω) = c f(ω), T_p f = λ_1 f, T_(p^k) f = λ_k f, T_(p^(k+1)) f = λ_(k+1) f, T_(p^(k−1)) f = λ_(k−1) f
                     ⇒ λ_1 λ_k f = λ_(k+1) f + p c λ_(k−1) f                       (p · x written as Σ_{b<p} x)
    hecke_pp_G0      the recursion for Gamma_0(N)-invariant f
    eigen_pp_G0      the eigenvalue recursion for Gamma_0(N)-invariant f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPs
import lib.TlatLin
import lib.TlatG0

namespace LibHeckePPe
open DetChain LibRing LibSum LibSemi LibHeckeLattice LibHeckePPs LibTlatLin LibGamma0

variable {V : Type} (K : CRing V)

/-- **Hecke eigenvalue recursion.** -/
theorem eigen_pp (q M' n' N' : Nat) (hn : (q + 2) * (M' + 1) = n' + 1) (hN : (q + 2) * (n' + 1) = N' + 1)
    (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (hpp : ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 LibSL2Z.Z b) ω) = f ω)
    (c l1 lk lk1 lkm : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (h1 : ∀ ω, Tlat K (q + 1) f ω = K.mul l1 (f ω)) (hk : ∀ ω, Tlat K n' f ω = K.mul lk (f ω))
    (hk1 : ∀ ω, Tlat K N' f ω = K.mul lk1 (f ω)) (hkm : ∀ ω, Tlat K M' f ω = K.mul lkm (f ω)) (ω : V × V) :
    K.mul (K.mul l1 lk) (f ω) = K.add (K.mul lk1 (f ω)) (sum (toSemi K) (fun _ => K.mul (K.mul c lkm) (f ω)) (rng (q + 2))) := by
  have e := hecke_pp_std K q M' n' N' hn hN hP hpp f hfT ω
  rw [tlat_ext K (q + 1) _ _ hk, tlat_smul, h1, hk1] at e
  rw [sum_ext (toSemi K) _ _ (fun _ => by rw [tlat_ext K M' _ _ hc, tlat_smul, hkm]) _] at e
  rw [sum_ext (toSemi K) (fun _ => K.mul (K.mul c lkm) (f ω)) (fun _ => K.mul c (K.mul lkm (f ω))) (fun _ => by lib_ring), ← e]
  lib_ring

theorem hecke_pp_G0 (Nl q M' n' N' : Nat) (hn : (q + 2) * (M' + 1) = n' + 1) (hN : (q + 2) * (n' + 1) = N' + 1)
    (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (hpp : ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1)
    (f : V × V → V) (hf : ∀ γ, G0 LibSL2Z.Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K (q + 1) (fun w => Tlat K n' f w) ω
      = K.add (Tlat K N' f ω)
          (sum (toSemi K) (fun _ => Tlat K M' (fun w => f (scl K (castZ K ((q + 2 : Nat) : Int)) w)) ω) (rng (q + 2))) :=
  hecke_pp_std K q M' n' N' hn hN hP hpp f (fun b ω => hf _ (g0_e12 LibSL2Z.Z (Nl : Int) b) ω) ω

theorem eigen_pp_G0 (Nl q M' n' N' : Nat) (hn : (q + 2) * (M' + 1) = n' + 1) (hN : (q + 2) * (n' + 1) = N' + 1)
    (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (hpp : ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1)
    (f : V × V → V) (hf : ∀ γ, G0 LibSL2Z.Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c l1 lk lk1 lkm : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (h1 : ∀ ω, Tlat K (q + 1) f ω = K.mul l1 (f ω)) (hk : ∀ ω, Tlat K n' f ω = K.mul lk (f ω))
    (hk1 : ∀ ω, Tlat K N' f ω = K.mul lk1 (f ω)) (hkm : ∀ ω, Tlat K M' f ω = K.mul lkm (f ω)) (ω : V × V) :
    K.mul (K.mul l1 lk) (f ω) = K.add (K.mul lk1 (f ω)) (sum (toSemi K) (fun _ => K.mul (K.mul c lkm) (f ω)) (rng (q + 2))) :=
  eigen_pp K q M' n' N' hn hN hP hpp f (fun b ω => hf _ (g0_e12 LibSL2Z.Z (Nl : Int) b) ω) c l1 lk lk1 lkm hc h1 hk hk1 hkm ω

end LibHeckePPe

#print axioms LibHeckePPe.eigen_pp
#print axioms LibHeckePPe.hecke_pp_G0
#print axioms LibHeckePPe.eigen_pp_G0
