/-
  lib/BaseChangeTw.lean — T46 shared library, cycle 584 (G301, G302, G303): tensor, twist and base change.

  Any commutative ring:
    bc_twist     L((cA)^k)(x) = L(A^k)(c^k x)              (any n; RSTrace.mpow_smul + TwistLocal)
    bc_kron      L((fl(A⊗B))^k) = L(fl(A^k ⊗ B^k))          (KronPowFlat.fl_pow + Kron.ppow_kron)
    bc2_sym      any 2×2: coefficients of L(A^k) are (1, −s_k, d^k) — polynomial version of the functional-equation form x²d^k L(1/(d^k x))
  Lean 4 core only, no axioms.
-/
import lib.BaseChange3

namespace LibBaseChangeTw
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum LibKron LibKronDetGen LibDivModOwn

variable {R : Type} (K : CRing R)

/-- **L((cA)^k)(x) = L(A^k)(c^k x).** -/
theorem bc_twist (n : Nat) (A : Nat → Nat → R) (c x : R) (k : Nat) :
    det K n (imx K (mpow (toSemi K) n (fun a b => K.mul c (A a b)) k) x) = det K n (imx K (mpow (toSemi K) n A k) (K.mul (pw K c k) x)) := by
  refine Eq.trans ?_ (LibTwistLocal.twist_euler K (pw K c k) n (mpow (toSemi K) n A k) x)
  exact det_ext K n _ _ (fun i j _ _ => by
    show K.add (idM K i j) (K.neg (K.mul x (mpow (toSemi K) n (fun a b => K.mul c (A a b)) k i j)))
      = K.add (idM K i j) (K.neg (K.mul x (K.mul (pw K c k) (mpow (toSemi K) n A k i j))))
    rw [LibRSTrace.mpow_smul K n c A k i j])

/-- **L((A⊗B)^k) = L(A^k ⊗ B^k).** -/
theorem bc_kron (n' m' : Nat) (A B : Nat → Nat → R) (k : Nat) (x : R) :
    det K ((m' + 1) * (n' + 1)) (imx K (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) k) x)
      = det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K (mpow (toSemi K) (n' + 1) A k) (mpow (toSemi K) (m' + 1) B k))) x) :=
  det_ext K _ _ _ (fun p q hp hq => by
    show K.add (idM K p q) (K.neg (K.mul x (mpow (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B)) k p q))) = _
    rw [LibKronPowFlat.fl_pow K n' m' (kron K A B) k p q hp hq]
    show K.add (idM K p q) (K.neg (K.mul x (ppow K (n' + 1) (m' + 1) (kron K A B) k (dm (m' + 1) p).1 (dm (m' + 1) p).2 (dm (m' + 1) q).1 (dm (m' + 1) q).2))) = _
    rw [ppow_kron K (n' + 1) (m' + 1) A B k _ _ _ _ (dm_lt m' (n' + 1) q (by rw [Nat.mul_comm]; exact hq)) (dm_inv m' q).2]
    rfl)

/-- **Functional-equation form of L(A^k) (2×2): x² coefficient = d^k, x coefficient = −s_k, constant 1.** -/
theorem bc2_sym (A : Nat → Nat → R) (k : Nat) (x : R) :
    det K 2 (imx K (mpow (toSemi K) 2 A k) x)
      = K.add (K.add K.one (K.neg (K.mul (LibPsum2.s K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k) x)))
          (K.mul (pw K (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) k) (K.mul x x)) :=
  LibBaseChange2.bc_gen K A k x

end LibBaseChangeTw

#print axioms LibBaseChangeTw.bc_twist
#print axioms LibBaseChangeTw.bc_kron

#print axioms LibBaseChangeTw.bc2_sym
