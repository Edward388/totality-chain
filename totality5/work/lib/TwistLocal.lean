/-
  lib/TwistLocal.lean — T46 shared library, cycle 539 (G219, G220, G221): unramified twists and traces of upper-triangular products.

  Any commutative ring, c : R (value of an unramified character):
    twist_euler      any M: det(I − x(cM)) = det(I − (cx)M)
    twist_tri        T upper triangular: det(I − x(cT)) = Π(1 − c t_i x)
    twist_kron       L((cT)⊗U)(x) = L(T⊗U)(cx)  (flattened tensor, general)
    tri_mul_psum     T, U upper triangular: tr (TU)^k = Σ (T_ii U_ii)^k
  Lean 4 core only, no axioms.
-/
import lib.NewtonTri5

namespace LibTwistLocal
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibTriEuler LibDivModOwn

variable {R : Type} (K : CRing R) (c : R)

/-- **det(I − x(cM)) = det(I − (cx)M).** -/
theorem twist_euler (n : Nat) (M : Nat → Nat → R) (x : R) :
    det K n (imx K (fun i j => K.mul c (M i j)) x) = det K n (imx K M (K.mul c x)) :=
  det_ext K n _ _ (fun i j _ _ => by
    show K.add (idM K i j) (K.neg (K.mul x (K.mul c (M i j)))) = K.add (idM K i j) (K.neg (K.mul (K.mul c x) (M i j)))
    generalize idM K i j = I; lib_ring)

/-- **L(cT) = Π(1 − c t_i x)** (T upper triangular). -/
theorem twist_tri (n : Nat) (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) (x : R) :
    det K n (imx K (fun i j => K.mul c (T i j)) x) = prodN K (fun i => K.add K.one (K.neg (K.mul (K.mul c (T i i)) x))) n := by
  rw [twist_euler, tri_euler K T _ n hT]
  exact LibKronTri.prodN_ext K n _ _ (fun i _ => by
    show K.add K.one (K.neg (K.mul (T i i) (K.mul c x))) = K.add K.one (K.neg (K.mul (K.mul c (T i i)) x)); lib_ring)

/-- **L((cT)⊗U)(x) = L(T⊗U)(cx).** -/
theorem twist_kron (N m : Nat) (T U : Nat → Nat → R) (x : R) :
    det K N (imx K (fl m (kron K (fun i j => K.mul c (T i j)) U)) x) = det K N (imx K (fl m (kron K T U)) (K.mul c x)) := by
  rw [← twist_euler]
  exact det_ext K N _ _ (fun p q _ _ => by
    show K.add (idM K p q) (K.neg (K.mul x (K.mul (K.mul c (T (dm m p).1 (dm m q).1)) (U (dm m p).2 (dm m q).2))))
      = K.add (idM K p q) (K.neg (K.mul x (K.mul c (K.mul (T (dm m p).1 (dm m q).1) (U (dm m p).2 (dm m q).2)))))
    generalize idM K p q = I; lib_ring)

/-- **tr (TU)^k = Σ (T_ii U_ii)^k** (upper triangular). -/
theorem tri_mul_psum (n : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < n → U i j = K.zero) (k : Nat) :
    trace (toSemi K) n (mpow (toSemi K) n (mmul (toSemi K) n T U) k)
      = sum (toSemi K) (fun i => pw K (K.mul (T i i) (U i i)) k) (rng n) := by
  rw [tri_psum K _ k n (fun i j hji hi => LibTriMul.tri_mul_lower K n T U hT hU i j hji hi)]
  exact sum_ext_mem (toSemi K) _ _ (rng n) (fun i hi => by
    show pw K (mmul (toSemi K) n T U i i) k = _
    rw [LibTriMul.tri_mul_diag K n T U hT hU i (LibBinom.mem_rng hi)])

end LibTwistLocal

#print axioms LibTwistLocal.twist_euler
#print axioms LibTwistLocal.twist_tri
#print axioms LibTwistLocal.twist_kron
#print axioms LibTwistLocal.tri_mul_psum
