/-
  lib/TriPow.lean — T46 shared library, cycle 528 (G201, G202): powers of upper triangular matrices, power traces of upper triangular Sym².

  Any commutative ring:
    tri_pow        T upper triangular ⇒ T^k upper triangular, (T^k)_ii = T_ii^k                 (TriMul induction)
    sym2_tri_psum  A₁₀ = 0 ⇒ tr(Sym²A)^k = a^{2k}…, i.e. (a²)^k + (ad)^k + (d²)^k   (Sym2Tri + TriEuler.tri_psum)
  Lean 4 core only, no axioms.
-/
import lib.NewtonTri4

namespace LibTriPow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibSym2

variable {R : Type} (K : CRing R)

/-- **T^k is upper triangular, diagonal = T_ii^k.** -/
theorem tri_pow (n : Nat) (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) : ∀ k,
    (∀ i j, j < i → i < n → mpow (toSemi K) n T k i j = K.zero)
    ∧ (∀ i, i < n → mpow (toSemi K) n T k i i = pw K (T i i) k)
  | 0 => by
    refine ⟨fun i j hji _ => ?_, fun i _ => ?_⟩
    · show indK (toSemi K) (decide (i = j)) = K.zero
      rw [decide_eq_false (fun (e : i = j) => by subst e; exact Nat.lt_irrefl _ hji)]; rfl
    · show indK (toSemi K) (decide (i = i)) = K.one
      rw [decide_eq_true rfl]; rfl
  | k + 1 => by
    have ⟨h1, h2⟩ := tri_pow n T hT k
    refine ⟨fun i j hji hi => LibTriMul.tri_mul_lower K n _ T h1 hT i j hji hi, fun i hi => ?_⟩
    show mmul (toSemi K) n (mpow (toSemi K) n T k) T i i = K.mul (pw K (T i i) k) (T i i)
    rw [LibTriMul.tri_mul_diag K n _ T h1 hT i hi, h2 i hi]

/-- **tr(Sym²A)^k = (a²)^k + (ad)^k + (d²)^k** (A₁₀ = 0). -/
theorem sym2_tri_psum (A : Nat → Nat → R) (h10 : A 1 0 = K.zero) (k : Nat) :
    trace (toSemi K) 3 (mpow (toSemi K) 3 (s2 K A) k)
      = K.add (K.add (pw K (K.mul (A 0 0) (A 0 0)) k) (pw K (K.mul (A 0 0) (A 1 1)) k)) (pw K (K.mul (A 1 1) (A 1 1)) k) := by
  rw [LibTriEuler.tri_psum K (s2 K A) k 3 (LibSym2Tri.s2_tri K A h10)]
  show K.add (pw K (K.mul (A 0 0) (A 0 0)) k) (K.add (pw K (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))) k)
      (K.add (pw K (K.mul (A 1 1) (A 1 1)) k) K.zero)) = _
  rw [h10, show K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) K.zero) = K.mul (A 0 0) (A 1 1) by lib_ring]
  generalize pw K (K.mul (A 0 0) (A 0 0)) k = p
  generalize pw K (K.mul (A 0 0) (A 1 1)) k = q
  generalize pw K (K.mul (A 1 1) (A 1 1)) k = r
  lib_ring

end LibTriPow

#print axioms LibTriPow.tri_pow
#print axioms LibTriPow.sym2_tri_psum
