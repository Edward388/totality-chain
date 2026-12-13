/-
  lib/TlatAL4.lean — T46 shared library: eigenvalues of an Atkin–Lehner matrix. If f is a Gamma_0(N)-invariant
  lattice function of weight k (s^k f(s ω) = f(ω) for s ≠ 0) and f(W_Q ω) = λ f(ω) for all ω, then
  Q^k λ² f(ω) = f(ω), because W_Q² = Q γ'' with γ'' ∈ Gamma_0(N) (lib/TlatAL.al_twice).
    al_eigen_sq     Q^k λ² f(ω) = f(ω)
    al_eigen_val    f(ω) ≠ 0 and cancellation in V ⇒ Q^k λ² = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatAL

namespace LibTlatAL4
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckePPs LibCastZ LibTlatAL

section
variable {V : Type} (K : CRing V)

/-- **Atkin–Lehner eigenvalue relation**: Q^k λ² f = f. -/
theorem al_eigen_sq (k : Nat) (Q M x y z w : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul Q M) γ → ∀ ω, f (actC K γ ω) = f ω) (hQ : castZ K Q ≠ K.zero)
    (lam : V) (he : ∀ ω, f (actC K (WQ Q M x y z w) ω) = K.mul lam (f ω)) (ω : V × V) :
    K.mul (pw K (castZ K Q) k) (K.mul (K.mul lam lam) (f ω)) = f ω := by
  have e1 : f (scl K (castZ K Q) ω) = K.mul (K.mul lam lam) (f ω) := by
    rw [← al_twice K Q M x y z w h f hf ω, he, he]; lib_ring
  rw [← e1]; exact hhom _ ω hQ

/-- **Atkin–Lehner eigenvalue**: Q^k λ² = 1 when f(ω) ≠ 0 and V has cancellation. -/
theorem al_eigen_val (k : Nat) (Q M x y z w : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul Q M) γ → ∀ ω, f (actC K γ ω) = f ω) (hQ : castZ K Q ≠ K.zero)
    (lam : V) (he : ∀ ω, f (actC K (WQ Q M x y z w) ω) = K.mul lam (f ω)) (ω : V × V)
    (hcan : ∀ a b c : V, c ≠ K.zero → K.mul a c = K.mul b c → a = b) (h0 : f ω ≠ K.zero) :
    K.mul (pw K (castZ K Q) k) (K.mul lam lam) = K.one := by
  refine hcan _ _ (f ω) h0 ?_
  have := al_eigen_sq K k Q M x y z w h f hhom hf hQ lam he ω
  calc K.mul (K.mul (pw K (castZ K Q) k) (K.mul lam lam)) (f ω)
      = K.mul (pw K (castZ K Q) k) (K.mul (K.mul lam lam) (f ω)) := by lib_ring
    _ = f ω := this
    _ = K.mul K.one (f ω) := by lib_ring
end

end LibTlatAL4

#print axioms LibTlatAL4.al_eigen_sq
#print axioms LibTlatAL4.al_eigen_val
