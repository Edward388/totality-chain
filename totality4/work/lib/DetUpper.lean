/-
  lib/DetUpper.lean — T46 shared library, cycle 271: determinant of an upper triangular matrix.

  Commutative ring K, LibDet.det (Laplace expansion along the first row):
    det_col0_zero   first column 0 (A i 0 = 0, i ≤ n) ⇒ det (n+1) A = 0
    det_split0      det (n+1) A = A₀₀ det(minor 0) + Σ_{j ≥ 1} …,  for j ≥ 1 the minor has first column A (i+1) 0
    det_upper       upper triangular (j < i ⇒ A i j = 0) ⇒ det = product of the diagonal
  (Counterpart of Det.det_lower; priority (c).)
  Lean 4 core only, no axioms.
-/
import lib.Det

namespace LibDetUpper
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

theorem rng_split (n : Nat) : rng (n + 1) = [0] ++ (rng n).map (fun i => 1 + i) := by
  rw [show n + 1 = 1 + n by lib_nat]; exact rng_add 1 n

/-- First-row expansion: the j = 0 term and the rest. -/
theorem det_split0 (n : Nat) (A : Nat → Nat → R) :
    det K (n + 1) A = K.add (K.mul (A 0 0) (det K n (minor A 0)))
      (sum (toSemi K) (fun i => K.mul (K.mul (sg K (1 + i)) (A 0 (1 + i))) (det K n (minor A (1 + i)))) (rng n)) := by
  show sum (toSemi K) _ (rng (n + 1)) = _
  rw [rng_split, sum_append, sum_map]
  show K.add (K.add (K.mul (K.mul K.one (A 0 0)) (det K n (minor A 0))) K.zero) _ = _
  lib_ring

/-- **First column 0 ⇒ determinant 0.** -/
theorem det_col0_zero : ∀ (n : Nat) (A : Nat → Nat → R), (∀ i, i < n + 1 → A i 0 = K.zero) → det K (n + 1) A = K.zero
  | 0, A, h => by
    rw [det_split0]
    show K.add (K.mul (A 0 0) K.one) K.zero = K.zero
    rw [h 0 (Nat.zero_lt_succ 0)]; lib_ring
  | m + 1, A, h => by
    rw [det_split0, h 0 (Nat.zero_lt_succ _)]
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun i hi => by
      have hz : det K (m + 1) (minor A (1 + i)) = K.zero := by
        apply det_col0_zero m (minor A (1 + i))
        intro r hr
        show A (r + 1) (cond (Nat.blt 0 (1 + i)) 0 (0 + 1)) = K.zero
        rw [show 1 + i = i + 1 by lib_nat]
        exact h (r + 1) (Nat.succ_lt_succ hr)
      rw [hz]; lib_ring)]
    rw [show sum (toSemi K) (fun _ => K.zero) (rng (m + 1)) = K.zero from sum_zero (toSemi K) _]; lib_ring

/-- **Determinant of an upper triangular matrix = product of the diagonal.** -/
theorem det_upper : ∀ (n : Nat) (A : Nat → Nat → R), (∀ i j, j < i → i < n → A i j = K.zero) → det K n A = diagProd K A n
  | 0, _, _ => rfl
  | n + 1, A, h => by
    rw [det_split0]
    have hrest : sum (toSemi K) (fun i => K.mul (K.mul (sg K (1 + i)) (A 0 (1 + i))) (det K n (minor A (1 + i)))) (rng n) = K.zero := by
      rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun i hi => by
        cases n with
        | zero => exact nomatch hi
        | succ m =>
          have hz : det K (m + 1) (minor A (1 + i)) = K.zero := by
            apply det_col0_zero K m (minor A (1 + i))
            intro r hr
            show A (r + 1) (cond (Nat.blt 0 (1 + i)) 0 (0 + 1)) = K.zero
            rw [show 1 + i = i + 1 by lib_nat]
            exact h (r + 1) 0 (Nat.zero_lt_succ r) (Nat.succ_lt_succ hr)
          rw [hz]; lib_ring)]
      exact sum_zero (toSemi K) _
    rw [hrest]
    show _ = K.mul (A 0 0) (diagProd K (fun i k => A (i + 1) (k + 1)) n)
    rw [det_ext K n (minor A 0) (fun i k => A (i + 1) (k + 1)) (fun i k _ _ => rfl),
      det_upper n (fun i k => A (i + 1) (k + 1)) (fun i j hji hi => h (i + 1) (j + 1) (Nat.succ_lt_succ hji) (Nat.succ_lt_succ hi))]
    lib_ring

end LibDetUpper

#print axioms LibDetUpper.det_split0
#print axioms LibDetUpper.det_col0_zero
#print axioms LibDetUpper.det_upper

#print axioms LibDetUpper.rng_split
