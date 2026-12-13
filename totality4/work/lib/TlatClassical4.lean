/-
  lib/TlatClassical4.lean — T46 shared library: the classical function F(z) = f(z, 1) of an SL_2(ℤ)-invariant lattice
  function f of weight k (lib/TlatClassical) under the generators and under a Hecke eigenvalue
  (over a commutative ring with an inverse function inv, x ≠ 0 ⇒ x inv x = 1, and 1 ≠ 0).
    inv_one            inv 1 = 1
    classical_T        f T-invariant ⇒ F(z + 1) = F(z)
    classical_S        f S-invariant ⇒ F(−inv z) = z^k F(z)             (z ≠ 0)
    classical_eigen    T_n f = λ f ⇒ Σ_{AD = n, 0 ≤ B < D} (inv D)^k F((A z + B) inv D) = λ F(z)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical3

namespace LibTlatClassical4
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor
  LibTlatClassical LibTlatClassical3 LibHeckeSum LibLegSum LibSum LibSemi LibHeckeBox

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)
  (h10 : K.one ≠ K.zero)

include hinv h10 in
theorem inv_one : inv K.one = K.one :=
  calc inv K.one = K.mul K.one (inv K.one) := by lib_ring
    _ = K.one := hinv K.one h10

include hinv h10 in
/-- **Periodicity**: f invariant under T = [[1, 1], [0, 1]] and of weight k ⇒ F(z + 1) = F(z). -/
theorem classical_T (k : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hT : ∀ ω, f (actC K (e12 Z Z.one) ω) = f ω) (z : V) : Fz K f (K.add z K.one) = Fz K f z := by
  have ej : jz K (Mc K (e12 Z Z.one)) z = K.one := by
    show K.add (K.mul (castZ K Z.zero) z) (castZ K Z.one) = K.one
    rw [show castZ K Z.zero = K.zero from rfl, show castZ K Z.one = K.one from castZ_one'' K]; lib_ring
  have hj : jz K (Mc K (e12 Z Z.one)) z ≠ K.zero := by rw [ej]; exact h10
  have h := classical_auto K inv hinv k f hhom (e12 Z Z.one) hT z hj
  have em : mob K inv (Mc K (e12 Z Z.one)) z = K.add z K.one := by
    show K.mul (K.add (K.mul (castZ K Z.one) z) (castZ K Z.one)) (inv (jz K (Mc K (e12 Z Z.one)) z)) = _
    rw [ej, inv_one K inv hinv h10, show castZ K Z.one = K.one from castZ_one'' K]; lib_ring
  rw [em, ej, pw_one'] at h
  rw [h]; lib_ring

include hinv in
/-- **Inversion**: f invariant under S = [[0, −1], [1, 0]] and of weight k ⇒ F(−inv z) = z^k F(z) for z ≠ 0. -/
theorem classical_S (k : Nat) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hS : ∀ ω, f (actC K sS ω) = f ω) (z : V) (hz : z ≠ K.zero) :
    Fz K f (K.neg (inv z)) = K.mul (pw K z k) (Fz K f z) := by
  have ej : jz K (Mc K sS) z = z := by
    show K.add (K.mul (castZ K Z.one) z) (castZ K Z.zero) = z
    rw [show castZ K Z.zero = K.zero from rfl, show castZ K Z.one = K.one from castZ_one'' K]; lib_ring
  have hj : jz K (Mc K sS) z ≠ K.zero := by rw [ej]; exact hz
  have h := classical_auto K inv hinv k f hhom sS hS z hj
  have em : mob K inv (Mc K sS) z = K.neg (inv z) := by
    show K.mul (K.add (K.mul (castZ K Z.zero) z) (castZ K (Z.neg Z.one))) (inv (jz K (Mc K sS) z)) = _
    have cn : castZ K (Z.neg Z.one) = K.neg K.one := by
      show castZ K (-(1 : Int)) = _; rw [castZ_neg, castZ_one'']
    rw [ej, cn, show castZ K Z.zero = K.zero from rfl]; lib_ring
  rw [em, ej] at h
  exact h

include hinv in
/-- **Hecke eigenfunctions classically**: T_n f = λ f ⇒ Σ (inv D)^k F((A z + B) inv D) = λ F(z). -/
theorem classical_eigen (k n : Nat) (f : V × V → V) (lam : V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hpos : ∀ m : Nat, castZ K ((m + 1 : Nat) : Int) ≠ K.zero)
    (heig : ∀ ω, Tlat K n f ω = K.mul lam (f ω)) (z : V) :
    sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x))
      (K.mul (pw K (inv (castZ K (x.2.2 : Int))) k)
        (Fz K f (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int))) (inv (castZ K (x.2.2 : Int)))))))
      (box (n + 2)) = K.mul lam (Fz K f z) := by
  rw [← fz_tlat K inv hinv k n f hhom hpos z]
  exact heig (z, K.one)
end

end LibTlatClassical4

#print axioms LibTlatClassical4.inv_one
#print axioms LibTlatClassical4.classical_T
#print axioms LibTlatClassical4.classical_S
#print axioms LibTlatClassical4.classical_eigen
