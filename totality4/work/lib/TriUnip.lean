/-
  lib/TriUnip.lean — T46 shared library, cycle 534 (G208, G209, G212): nilpotent/unipotent parts and GL2 upper triangular base change.

  Any commutative ring:
    prodN_one        Π_{i<n} 1 = 1
    nil_euler        N upper triangular with zero diagonal ⇒ det(I − xN) = 1
    nil_psum         same N: tr N^(k+1) = 0
    jordan_euler     D diagonal, N upper triangular with zero diagonal ⇒ det(I − x(D + N)) = det(I − xD)   (local-factor version of the Jordan decomposition)
    bc2_tri / bc2_tri3   T 2×2, T₁₀ = 0: det(I − xT²) = 1 − (t² − 2d)x + d²x²,  det(I − xT³) = 1 − (t³ − 3td)x + d³x²
  Lean 4 core only, no axioms.
-/
import lib.TriBCRS

namespace LibTriUnip
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibTriEuler

variable {R : Type} (K : CRing R)

theorem prodN_one : ∀ n, prodN K (fun _ => K.one) n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul K.one (prodN K (fun _ => K.one) n) = K.one; rw [prodN_one n]; lib_ring

variable (n : Nat) (N : Nat → Nat → R) (hN : ∀ i j, j < i → i < n → N i j = K.zero) (hd : ∀ i, i < n → N i i = K.zero)

include hN hd in
/-- **det(I − xN) = 1** (N nilpotent upper triangular). -/
theorem nil_euler (x : R) : det K n (imx K N x) = K.one := by
  rw [tri_euler K N x n hN]
  refine Eq.trans ?_ (prodN_one K n)
  exact LibKronTri.prodN_ext K n _ (fun _ => K.one) (fun i hi => by
    show K.add K.one (K.neg (K.mul (N i i) x)) = K.one
    rw [hd i hi]; lib_ring)

include hN hd in
/-- **tr N^(k+1) = 0.** -/
theorem nil_psum (k : Nat) : trace (toSemi K) n (mpow (toSemi K) n N (k + 1)) = K.zero := by
  rw [tri_psum K N (k + 1) n hN]
  refine (sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun i hi => ?_)).trans (sum_zero (toSemi K) _)
  show K.mul (pw K (N i i) k) (N i i) = K.zero
  rw [hd i (LibBinom.mem_rng hi)]; lib_ring

include hN hd in
/-- **L(D + N) = L(D)** (D diagonal, N nilpotent upper triangular). -/
theorem jordan_euler (D : Nat → Nat → R) (hD : ∀ i j, i ≠ j → D i j = K.zero) (x : R) :
    det K n (imx K (fun i j => K.add (D i j) (N i j)) x) = det K n (imx K D x) := by
  have hDt : ∀ i j, j < i → i < n → D i j = K.zero := fun i j hji _ => hD i j (fun e => by subst e; exact Nat.lt_irrefl _ hji)
  rw [tri_euler K _ x n (fun i j hji hi => by show K.add (D i j) (N i j) = K.zero; rw [hDt i j hji hi, hN i j hji hi]; lib_ring),
    tri_euler K D x n hDt]
  exact LibKronTri.prodN_ext K n _ _ (fun i hi => by
    show K.add K.one (K.neg (K.mul (K.add (D i i) (N i i)) x)) = _
    rw [hd i hi]; show _ = K.add K.one (K.neg (K.mul (D i i) x)); lib_ring)

variable (T : Nat → Nat → R) (h10 : T 1 0 = K.zero)

theorem tri2 (h10 : T 1 0 = K.zero) : ∀ i j, j < i → i < 2 → T i j = K.zero := by
  intro i j hji hi
  rcases LibSym2.three i (Nat.lt_trans hi (by decide)) with rfl | rfl | rfl
  · exact absurd hji (Nat.not_lt_zero _)
  · rcases LibSym2.three j (Nat.lt_trans hji (by decide)) with rfl | rfl | rfl
    · exact h10
    · exact absurd hji (Nat.lt_irrefl _)
    · exact absurd hji (by decide)
  · exact absurd hi (by decide)

include h10 in
/-- **det(I − xT²) = 1 − (t² − 2d)x + d²x²** (T₁₀ = 0). -/
theorem bc2_tri (x : R) :
    det K 2 (imx K (mpow (toSemi K) 2 T 2) x)
      = K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.add (T 0 0) (T 1 1)) (K.add (T 0 0) (T 1 1)))
          (K.neg (K.mul (K.add K.one K.one) (K.mul (T 0 0) (T 1 1))))) x)))
          (K.mul (K.mul (K.mul (T 0 0) (T 1 1)) (K.mul (T 0 0) (T 1 1))) (K.mul x x)) := by
  rw [LibBaseChangeTri.bc_tri K 2 T (tri2 K T h10) 2 x]
  show K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (T 0 0)) (T 0 0)) x)))
    (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul K.one (T 1 1)) (T 1 1)) x))) K.one) = _
  lib_ring

include h10 in
/-- **det(I − xT³) = 1 − (t³ − 3td)x + d³x²** (T₁₀ = 0). -/
theorem bc2_tri3 (x : R) :
    det K 2 (imx K (mpow (toSemi K) 2 T 3) x)
      = K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.mul (K.add (T 0 0) (T 1 1)) (K.add (T 0 0) (T 1 1))) (K.add (T 0 0) (T 1 1)))
          (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.add (T 0 0) (T 1 1)) (K.mul (T 0 0) (T 1 1)))))) x)))
          (K.mul (K.mul (K.mul (K.mul (T 0 0) (T 1 1)) (K.mul (T 0 0) (T 1 1))) (K.mul (T 0 0) (T 1 1))) (K.mul x x)) := by
  rw [LibBaseChangeTri.bc_tri K 2 T (tri2 K T h10) 3 x]
  show K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one (T 0 0)) (T 0 0)) (T 0 0)) x)))
    (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one (T 1 1)) (T 1 1)) (T 1 1)) x))) K.one) = _
  lib_ring

end LibTriUnip

#print axioms LibTriUnip.nil_euler
#print axioms LibTriUnip.nil_psum
#print axioms LibTriUnip.jordan_euler
#print axioms LibTriUnip.bc2_tri
#print axioms LibTriUnip.bc2_tri3

#print axioms LibTriUnip.prodN_one
#print axioms LibTriUnip.tri2
