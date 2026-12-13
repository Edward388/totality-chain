/-
  lib/TlatClassical6.lean — T46 shared library: nebentypus and level raising on the classical function
  F(z) = f(z, 1) of a lattice function f of weight k (lib/TlatClassical), over a commutative ring with an inverse
  function inv (x ≠ 0 ⇒ x inv x = 1).
    classical_char     f(M ω) = c f(ω), f of weight k ⇒ F(M z) = c (c_M z + d_M)^k F(z)       (nebentypus)
    bd_homog           B_d keeps weight k: s^k (B_d f)(s ω) = (B_d f)(ω)
    classical_bd       f Gamma_0(N)-invariant of weight k ⇒ G(z) = F(d z) satisfies G(γ z) = (c z + e)^k G(z)
                       for γ = [[a, b], [c, e]] ∈ Gamma_0(N d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical5

namespace LibTlatClassical6
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor
  LibTlatClassical LibTlatClassical3 LibTlatBd LibGamma0 LibTlatHomog

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

include hinv in
/-- **Nebentypus classically**: f(M ω) = c f(ω) ⇒ F(M z) = c (c_M z + d_M)^k F(z). -/
theorem classical_char (k : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (M : M2 Int) (c : V) (hM : ∀ ω, f (actC K M ω) = K.mul c (f ω)) (z : V) (hj : jz K (Mc K M) z ≠ K.zero) :
    Fz K f (mob K inv (Mc K M) z) = K.mul c (K.mul (pw K (jz K (Mc K M) z) k) (Fz K f z)) := by
  show f (mob K inv (Mc K M) z, K.one) = K.mul c (K.mul (pw K (jz K (Mc K M) z) k) (f (z, K.one)))
  rw [← hhom _ (mob K inv (Mc K M) z, K.one) hj, scl_mob K inv hinv M z hj, hM]; lib_ring

/-- B_d keeps weight k. -/
theorem bd_homog (k d : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω) (s : V) (ω : V × V) (hs : s ≠ K.zero) :
    K.mul (pw K s k) (Bd K d f (scl K s ω)) = Bd K d f ω := by
  show K.mul (pw K s k) (f (actC K (LibHeckeAct.U d 0 1) (scl K s ω))) = f (actC K (LibHeckeAct.U d 0 1) ω)
  rw [actC_scl]; exact hhom s _ hs

include hinv in
/-- **Level raising classically**: G(z) = F(d z) is automorphic of weight k for Gamma_0(N d). -/
theorem classical_bd (k Nl d : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z ((Nl * d : Nat) : Int) γ) (z : V) (hj : jz K (Mc K γ) z ≠ K.zero) :
    Fz K f (K.mul (castZ K (d : Int)) (mob K inv (Mc K γ) z))
      = K.mul (pw K (jz K (Mc K γ) z) k) (Fz K f (K.mul (castZ K (d : Int)) z)) := by
  rw [← fz_bd K d f, ← fz_bd K d f]
  exact classical_auto K inv hinv k (Bd K d f) (fun s ω hs => bd_homog K k d f hhom s ω hs) γ
    (fun ω => bd_G0 K Nl d f hf γ hγ ω) z hj
end

end LibTlatClassical6

#print axioms LibTlatClassical6.classical_char
#print axioms LibTlatClassical6.bd_homog
#print axioms LibTlatClassical6.classical_bd
