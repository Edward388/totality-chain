/-
  lib/HeckeUniq.lean — T46 shared library: uniqueness of the Hecke representatives of lib/HeckeRep. If
  γ [[A, B], [0, D]] = [[A', B'], [0, D']] with det γ = 1, A ≥ 1, 0 ≤ B < D and 0 ≤ B' < D', then γ = I and the
  two triples agree, so SL_2(ℤ) \ Δ_n is in bijection with {(A, B, D) : A D = n, 0 ≤ B < D}.
    c_zero         c A = 0, A ≥ 1 ⇒ c = 0
    hecke_unique   (A, B, D) = (A', B', D')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRep
import lib.Gamma0Coset

namespace LibHeckeUniq
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibHeckeRep

theorem c_zero (c : Int) (A : Nat) (hA : 0 < A) (h : Z.mul c (A : Int) = Z.zero) : c = Z.zero := by
  have e : c.natAbs * A = 0 := by
    calc c.natAbs * A = c.natAbs * (A : Int).natAbs := by rw [Int.natAbs_natCast]
      _ = (Z.mul c (A : Int)).natAbs := (LibNormPiA.natAbs_mul _ _).symm
      _ = 0 := by rw [h]; rfl
  cases hc : c.natAbs with
  | zero => exact zero_of_natAbs c hc
  | succ m =>
    rw [hc] at e
    cases A with
    | zero => exact absurd hA (Nat.lt_irrefl 0)
    | succ A0 =>
      have : (m + 1) * (A0 + 1) = ((m + 1) * A0 + m) + 1 := by lib_nat
      rw [this] at e
      exact Nat.noConfusion e

/-- **Uniqueness of Hecke representatives.** -/
theorem hecke_unique (γ : M2 Int) (hγ : det2 Z γ = Z.one) (A B D A' B' D' : Nat) (hA : 0 < A)
    (hB : B < D) (hB' : B' < D')
    (h : mmul Z γ ⟨(A : Int), (B : Int), Z.zero, (D : Int)⟩ = ⟨(A' : Int), (B' : Int), Z.zero, (D' : Int)⟩) :
    A = A' ∧ B = B' ∧ D = D' := by
  cases γ with
  | mk a b c d =>
    have h00 : Z.add (Z.mul a (A : Int)) (Z.mul b Z.zero) = (A' : Int) := congrArg M2.m00 h
    have h01 : Z.add (Z.mul a (B : Int)) (Z.mul b (D : Int)) = (B' : Int) := congrArg M2.m01 h
    have h10 : Z.add (Z.mul c (A : Int)) (Z.mul d Z.zero) = Z.zero := congrArg M2.m10 h
    have h11 : Z.add (Z.mul c (B : Int)) (Z.mul d (D : Int)) = (D' : Int) := congrArg M2.m11 h
    have hc : c = Z.zero := c_zero c A hA (by rw [← h10]; lib_ring)
    subst hc
    have had : Z.mul a d = Z.one := by
      have e : Z.add (Z.mul a d) (Z.neg (Z.mul b Z.zero)) = Z.one := hγ
      rw [← e]; lib_ring
    have hA1 : a.natAbs = 1 := nat_mul_one a.natAbs d.natAbs
      (by rw [← LibNormPiA.natAbs_mul]; show (Z.mul a d).natAbs = 1; rw [had]; rfl)
    have ha : a = Z.one := by
      cases Int.natAbs_eq a with
      | inl e => rw [hA1] at e; exact e
      | inr e =>
        rw [hA1] at e
        have e' : a = Z.neg Z.one := e
        subst e'
        cases A with
        | zero => exact absurd hA (Nat.lt_irrefl 0)
        | succ A0 => exact (neg_ne_pos A' A0 (by rw [← h00]; lib_ring)).elim
    subst ha
    have hd : d = Z.one := by rw [← had]; lib_ring
    subst hd
    have eA : A = A' := Int.ofNat.inj (show (A : Int) = (A' : Int) by rw [← h00]; lib_ring)
    have eD : D = D' := Int.ofNat.inj (show (D : Int) = (D' : Int) by rw [← h11]; lib_ring)
    subst eD
    have eB : B' = B := LibGamma0Coset.diff_zero D B' B hB' hB ⟨b, by rw [← h01]; lib_ring⟩
    exact ⟨eA, eB.symm, rfl⟩

end LibHeckeUniq

#print axioms LibHeckeUniq.c_zero
#print axioms LibHeckeUniq.hecke_unique
