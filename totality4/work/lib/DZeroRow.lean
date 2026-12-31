/-
  lib/DZeroRow.lean — T46 shared library, cycle 615 (G359c-1): lowering the degree of D for a matrix with a zero row.

  Any commutative ring, row r₀ of A is 0 (r₀ < n), A' = setRow A r₀ (B r₀), B' = setRow B r₀ 0:
    D0_at0       D_0(A, B, 0) = det A
    D_zero_row   D_{k+1}(A, B, 0) = D_k(A', B', 0)        (coefficient version of det(A + xB) = x·det(A' + xB'))
  Lean 4 core only, no axioms.
-/
import lib.CharPolyC

namespace LibDZeroRow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPoly LibDetDep

variable {R : Type} (K : CRing R)

def zr : Nat → R := fun _ => K.zero

theorem D0_at0 (n : Nat) (A B : Nat → Nat → R) : D K 0 n A B K.zero = det K n A := by
  rw [D_zero]; exact LibDetPert2.pl_zero K A B n

theorem D_zero_row : ∀ (n r0 k : Nat) (A B : Nat → Nat → R), r0 < n → (∀ c, A r0 c = K.zero) →
    D K (k + 1) n A B K.zero = D K k n (setRow A r0 (B r0)) (setRow B r0 (zr K)) K.zero
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, 0, A, B, _, hz => by
    rw [D0_at0]
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K 0 n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K 1 n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (minor A j))) (rng (n + 1))
    exact sum_ext (toSemi K) _ _ (fun j => by
      rw [D0_at0, hz j]; generalize D K 1 n (minor A j) (minor B j) K.zero = q
      generalize det K n (minor A j) = d; generalize sg K j = s; lib_ring) _
  | n + 1, 0, k + 1, A, B, _, hz => by
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K (k + 1) n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K (k + 2) n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul K.zero (D K k n (minor A j) (minor B j) K.zero)) (K.mul (B 0 j) (D K (k + 1) n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
    exact sum_ext (toSemi K) _ _ (fun j => by
      rw [hz j]; generalize D K (k + 2) n (minor A j) (minor B j) K.zero = q
      generalize D K (k + 1) n (minor A j) (minor B j) K.zero = d; generalize D K k n (minor A j) (minor B j) K.zero = e
      generalize sg K j = s; lib_ring) _
  | n + 1, r + 1, 0, A, B, h, hz => by
    have hr : r < n := Nat.lt_of_succ_lt_succ h
    rw [D0_at0]
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K 0 n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K 1 n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (setRow (minor A j) r (minor B j r)))) (rng (n + 1))
    exact sum_ext (toSemi K) _ _ (fun j => by
      rw [D0_at0, LibDetRow.det_row_zero K n (minor A j) r hr (fun c => hz _),
        D_zero_row n r 0 (minor A j) (minor B j) hr (fun c => hz _), D0_at0]
      generalize det K n (setRow (minor A j) r (minor B j r)) = d; generalize sg K j = s; lib_ring) _
  | n + 1, r + 1, k + 1, A, B, h, hz => by
    have hr : r < n := Nat.lt_of_succ_lt_succ h
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K (k + 1) n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K (k + 2) n (minor A j) (minor B j) K.zero)))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K k n (setRow (minor A j) r (minor B j r)) (setRow (minor B j) r (zr K)) K.zero))
          (K.mul (A 0 j) (D K (k + 1) n (setRow (minor A j) r (minor B j r)) (setRow (minor B j) r (zr K)) K.zero)))) (rng (n + 1))
    exact sum_ext (toSemi K) _ _ (fun j => by
      rw [D_zero_row n r k (minor A j) (minor B j) hr (fun c => hz _), D_zero_row n r (k + 1) (minor A j) (minor B j) hr (fun c => hz _)]) _

end LibDZeroRow

#print axioms LibDZeroRow.D_zero_row

#print axioms LibDZeroRow.D0_at0
