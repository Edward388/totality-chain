/-
  lib/TlatAL2.lean — T46 shared library: the Atkin–Lehner image f(W_Q ·) (lib/TlatAL) on the classical function
  F(z) = f(z, 1), over a commutative ring with an inverse function inv (x ≠ 0 ⇒ x inv x = 1).
    comp_weight         f(M ·) keeps weight k for every integer matrix M
    classical_al        f Gamma_0(N)-invariant of weight k ⇒ the classical function of f(W_Q ·) is automorphic of
                        weight k for Gamma_0(N)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatAL
import lib.TlatClassical8

namespace LibTlatAL2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor
  LibTlatClassical LibGamma0 LibTlatHomog LibTlatAL

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

/-- f(M ·) keeps weight k. -/
theorem comp_weight (k : Nat) (M : M2 Int) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω) (s : V) (ω : V × V) (hs : s ≠ K.zero) :
    K.mul (pw K s k) (f (actC K M (scl K s ω))) = f (actC K M ω) := by
  rw [actC_scl]; exact hhom s _ hs

include hinv in
/-- **Classical Atkin–Lehner**: the classical function of f(W_Q ·) is automorphic of weight k for Gamma_0(N). -/
theorem classical_al (k : Nat) (Q M x y z w : Int) (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y M) z) = Z.one)
    (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul Q M) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Z.mul Q M) γ) (z0 : V) (hj : jz K (Mc K γ) z0 ≠ K.zero) :
    Fz K (fun w0 => f (actC K (WQ Q M x y z w) w0)) (mob K inv (Mc K γ) z0)
      = K.mul (pw K (jz K (Mc K γ) z0) k) (Fz K (fun w0 => f (actC K (WQ Q M x y z w) w0)) z0) :=
  classical_auto K inv hinv k (fun w0 => f (actC K (WQ Q M x y z w) w0))
    (fun s ω hs => comp_weight K k (WQ Q M x y z w) f hhom s ω hs) γ
    (fun ω => al_G0 K Q M x y z w h f hf γ hγ ω) z0 hj
end

end LibTlatAL2

#print axioms LibTlatAL2.comp_weight
#print axioms LibTlatAL2.classical_al
