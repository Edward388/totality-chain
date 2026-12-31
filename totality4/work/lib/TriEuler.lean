/-
  lib/TriEuler.lean — T46 shared library, cycle 517 (G183, G185): local factors of upper-triangular matrices.

  Any commutative ring, T n×n, T_{ij} = 0 (j < i < n):
    prodN_last   Π_{i<N+1} f i = (Π_{i<N} f i) · f N
    tri_euler    det(I − xT) = Π_{i<n}(1 − T_{ii} x)
    mpow_one     power of a 1×1 matrix = power of its entry
    tri_psum     tr T^k = Σ_{i<n} T_{ii}^k                                  (G185, BlockPow induction)
  (Induction via BlockEuler with blocks n + 1 = n ⊕ 1. Borel form with Satake parameters on the diagonal — local factors without semisimplification.)
  Lean 4 core only, no axioms.
-/
import lib.BlockPow

namespace LibTriEuler
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum

variable {R : Type} (K : CRing R)

theorem prodN_last : ∀ (N : Nat) (f : Nat → R), prodN K f (N + 1) = K.mul (prodN K f N) (f N)
  | 0, f => by show K.mul (f 0) K.one = K.mul K.one (f 0); lib_ring
  | N + 1, f => by
    show K.mul (f 0) (prodN K (fun k => f (k + 1)) (N + 1)) = K.mul (K.mul (f 0) (prodN K (fun k => f (k + 1)) N)) (f (N + 1))
    rw [prodN_last N (fun k => f (k + 1))]; lib_ring

/-- **det(I − xT) = Π(1 − T_ii x)** (upper triangular). -/
theorem tri_euler (T : Nat → Nat → R) (x : R) : ∀ n, (∀ i j, j < i → i < n → T i j = K.zero) →
    det K n (imx K T x) = prodN K (fun i => K.add K.one (K.neg (K.mul (T i i) x))) n
  | 0, _ => rfl
  | n + 1, hT => by
    rw [LibBlockEuler.block_euler K n 1 T x (fun i j hi hi' hj =>
        hT i j (Nat.lt_of_lt_of_le hj hi) hi'),
      tri_euler T x n (fun i j hji hi => hT i j hji (Nat.lt_succ_of_lt hi)), prodN_last, LibDet.det_one]
    show K.mul _ (K.add (indK (toSemi K) (decide (0 = 0))) (K.neg (K.mul x (T (n + 0) (n + 0))))) = K.mul _ (K.add K.one (K.neg (K.mul (T n n) x)))
    rw [decide_eq_true rfl]
    show K.mul _ (K.add K.one (K.neg (K.mul x (T n n)))) = _
    lib_ring

theorem mpow_one (B : Nat → Nat → R) : ∀ k, mpow (toSemi K) 1 B k 0 0 = pw K (B 0 0) k
  | 0 => rfl
  | k + 1 => by
    show K.add (K.mul (mpow (toSemi K) 1 B k 0 0) (B 0 0)) K.zero = K.mul (pw K (B 0 0) k) (B 0 0)
    rw [mpow_one B k]; lib_ring

/-- **tr T^k = Σ T_ii^k** (upper triangular). -/
theorem tri_psum (T : Nat → Nat → R) (k : Nat) : ∀ n, (∀ i j, j < i → i < n → T i j = K.zero) →
    trace (toSemi K) n (mpow (toSemi K) n T k) = sum (toSemi K) (fun i => pw K (T i i) k) (rng n)
  | 0, _ => rfl
  | n + 1, hT => by
    rw [LibBlockPow.tr_block_pow K n 1 T (fun s j hs hj => hT (n + s) j (Nat.lt_of_lt_of_le hj (Nat.le_add_right n s))
        (Nat.add_lt_add_left hs n)),
      tri_psum T k n (fun i j hji hi => hT i j hji (Nat.lt_succ_of_lt hi)), sum_rng_succ]
    show K.add _ (K.add (mpow (toSemi K) 1 (fun i j => T (n + i) (n + j)) k 0 0) K.zero) = _
    rw [mpow_one]
    show K.add (sum (toSemi K) (fun i => pw K (T i i) k) (rng n)) (K.add (pw K (T n n) k) K.zero)
      = K.add (sum (toSemi K) (fun i => pw K (T i i) k) (rng n)) (pw K (T n n) k)
    generalize sum (toSemi K) (fun i => pw K (T i i) k) (rng n) = S
    generalize pw K (T n n) k = a
    lib_ring

end LibTriEuler

#print axioms LibTriEuler.prodN_last
#print axioms LibTriEuler.tri_euler
#print axioms LibTriEuler.tri_psum

#print axioms LibTriEuler.mpow_one
