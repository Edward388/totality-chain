/-
  lib/TlatClassical.lean — T46 shared library: from lattice functions to classical modular forms. For a lattice
  function f : V × V → V of weight k (s^k f(s ω) = f(ω) for s ≠ 0) put F(z) = f(z, 1). If f is invariant under an
  integer matrix M = [[a, b], [c, d]], then F(M z) = (c z + d)^k F(z) wherever c z + d ≠ 0 (M z the Möbius
  transformation of lib/MobiusTr over a commutative ring with an inverse function inv).
    Mc, Fz              M with entries cast into V; F(z) = f(z, 1)
    scl_mob             (c z + d) · (M z, 1) = M (z, 1)
    classical_auto      f(M ·) = f, f of weight k ⇒ F(M z) = (c z + d)^k F(z)
    classical_G         the same for every M of a set G under which f is invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPs
import lib.MobiusTr

namespace LibTlatClassical
open DetChain LibRing LibHamSplit LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

/-- The integer matrix M with its entries cast into V. -/
def Mc (M : M2 Int) : M2 V := ⟨castZ K M.m00, castZ K M.m01, castZ K M.m10, castZ K M.m11⟩

/-- The classical function F(z) = f(z, 1) of a lattice function f. -/
def Fz (f : V × V → V) (z : V) : V := f (z, K.one)

include hinv in
/-- (c z + d) · (M z, 1) = M (z, 1). -/
theorem scl_mob (M : M2 Int) (z : V) (hj : jz K (Mc K M) z ≠ K.zero) :
    scl K (jz K (Mc K M) z) (mob K inv (Mc K M) z, K.one) = actC K M (z, K.one) := by
  have h := hinv _ hj
  refine Prod.ext ?_ ?_
  · show K.mul (jz K (Mc K M) z) (K.mul (num K (Mc K M) z) (inv (jz K (Mc K M) z)))
      = K.add (K.mul (castZ K M.m00) z) (K.mul (castZ K M.m01) K.one)
    rw [show K.mul (jz K (Mc K M) z) (K.mul (num K (Mc K M) z) (inv (jz K (Mc K M) z)))
        = K.mul (num K (Mc K M) z) (K.mul (jz K (Mc K M) z) (inv (jz K (Mc K M) z))) by lib_ring, h]
    show K.mul (K.add (K.mul (castZ K M.m00) z) (castZ K M.m01)) K.one = _
    lib_ring
  · show K.mul (K.add (K.mul (castZ K M.m10) z) (castZ K M.m11)) K.one
      = K.add (K.mul (castZ K M.m10) z) (K.mul (castZ K M.m11) K.one)
    lib_ring

include hinv in
/-- **Classical automorphy**: f invariant under M and of weight k ⇒ F(M z) = (c z + d)^k F(z). -/
theorem classical_auto (k : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (M : M2 Int) (hM : ∀ ω, f (actC K M ω) = f ω) (z : V) (hj : jz K (Mc K M) z ≠ K.zero) :
    Fz K f (mob K inv (Mc K M) z) = K.mul (pw K (jz K (Mc K M) z) k) (Fz K f z) := by
  show f (mob K inv (Mc K M) z, K.one) = K.mul (pw K (jz K (Mc K M) z) k) (f (z, K.one))
  rw [← hhom _ (mob K inv (Mc K M) z, K.one) hj, scl_mob K inv hinv M z hj, hM]

include hinv in
/-- The same for every matrix of a set G under which f is invariant (e.g. Gamma_0(N) of lib/Gamma0). -/
theorem classical_G (G : M2 Int → Prop) (k : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hG : ∀ γ, G γ → ∀ ω, f (actC K γ ω) = f ω) (M : M2 Int) (hM : G M) (z : V) (hj : jz K (Mc K M) z ≠ K.zero) :
    Fz K f (mob K inv (Mc K M) z) = K.mul (pw K (jz K (Mc K M) z) k) (Fz K f z) :=
  classical_auto K inv hinv k f hhom M (hG M hM) z hj
end

end LibTlatClassical

#print axioms LibTlatClassical.scl_mob
#print axioms LibTlatClassical.classical_auto
#print axioms LibTlatClassical.classical_G
