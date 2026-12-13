/-
  lib/TlatClassical7.lean — T46 shared library: the round trip of the classical bridge and the classical Hecke
  operator on Gamma_0(N), over a commutative ring with an inverse function inv (x ≠ 0 ⇒ x inv x = 1).
    roundtrip          f of weight k, ω2 ≠ 0 ⇒ ω2^(−k) F(ω1/ω2) = f(ω)   (lib/TlatClassical2.fL of F(z) = f(z, 1))
    tlat_weight        T_n keeps weight k
    classical_tn_G0    f Gamma_0(N)-invariant of weight k, (n + 1, N) = 1 ⇒ the classical function of T_n f is
                       automorphic of weight k for Gamma_0(N)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical6
import lib.TlatG0

namespace LibTlatClassical7
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor
  LibTlatClassical LibTlatClassical2 LibTlatClassical3 LibGamma0 LibTlatHomog LibTlatG0 LibCRTList

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

include hinv in
/-- **Round trip**: the lattice function of F(z) = f(z, 1) is f again (ω2 ≠ 0). -/
theorem roundtrip (k : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω) (ω : V × V) (h2 : ω.2 ≠ K.zero) :
    fL K inv k (Fz K f) ω = f ω := by
  obtain ⟨w1, w2⟩ := ω
  have h2' : w2 ≠ K.zero := h2
  have hu := hinv w2 h2'
  have e : scl K w2 (K.mul w1 (inv w2), K.one) = (w1, w2) := by
    refine Prod.ext ?_ ?_
    · show K.mul w2 (K.mul w1 (inv w2)) = w1
      rw [show K.mul w2 (K.mul w1 (inv w2)) = K.mul w1 (K.mul w2 (inv w2)) by lib_ring, hu]; lib_ring
    · show K.mul w2 K.one = w2; lib_ring
  show K.mul (pw K (inv w2) k) (f (K.mul w1 (inv w2), K.one)) = f (w1, w2)
  rw [← f_scl_inv K inv hinv k f hhom w2 _ h2', e]

include hinv in
/-- T_n keeps weight k. -/
theorem tlat_weight (k n : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω) (s : V) (ω : V × V) (hs : s ≠ K.zero) :
    K.mul (pw K s k) (Tlat K n f (scl K s ω)) = Tlat K n f ω := by
  rw [tlat_homog K n f s (pw K (inv s) k) (fun w => f_scl_inv K inv hinv k f hhom s w hs) ω]
  rw [show K.mul (pw K s k) (K.mul (pw K (inv s) k) (Tlat K n f ω))
      = K.mul (pw K (K.mul s (inv s)) k) (Tlat K n f ω) by rw [pw_mul']; lib_ring, hinv s hs, pw_one']
  lib_ring

include hinv in
/-- **Classical Hecke operator on Gamma_0(N)**: the classical function of T_n f is automorphic of weight k. -/
theorem classical_tn_G0 (k n N : Nat) (hc : cop (n + 1) N) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (N : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (N : Int) γ) (z : V) (hj : jz K (Mc K γ) z ≠ K.zero) :
    Fz K (Tlat K n f) (mob K inv (Mc K γ) z) = K.mul (pw K (jz K (Mc K γ) z) k) (Fz K (Tlat K n f) z) :=
  classical_auto K inv hinv k (Tlat K n f) (fun s ω hs => tlat_weight K inv hinv k n f hhom s ω hs) γ
    (fun ω => hecke_lattice_G0 K n N hc f hf γ hγ ω) z hj
end

end LibTlatClassical7

#print axioms LibTlatClassical7.roundtrip
#print axioms LibTlatClassical7.tlat_weight
#print axioms LibTlatClassical7.classical_tn_G0
