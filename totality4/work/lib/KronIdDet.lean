/-
  lib/KronIdDet.lean — T46 shared library, cycle 479 (G128b3): det(A ⊗ I_m) = (det A)^m (flattening (i, j) ↦ i·m + j).

  Any commutative ring, A (n×n), n = n' + 1, m = m' + 1:
    sz_eq        RepDet.sz n m = m · n
    repE         (B⊕…⊕B)_{(j·n + i), (j'·n + i')} = [j = j'] B_{ii'}       (i, i' < n, j, j' < m)
    flatAI       flattening of (A ⊗ I_m): F_{pq} = A_{(dm p).1 (dm q).1} · [(dm p).2 = (dm q).2]
    det_AI       det F = (det A)^m
  (Shuffle ρ(j·n + i) = i·m + j gives F∘ρ = I_m ⊗ A = RepDet.rep, PermConj.det_conj, RepDet.det_rep.)
  Lean 4 core only, no axioms.
-/
import lib.DivModOwn

namespace LibKronIdDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibDsumPow LibRepDet LibDivModOwn

variable {R : Type} (K : CRing R)

theorem sz_eq (n : Nat) : ∀ m, sz n m = m * n
  | 0 => by show 0 = 0 * n; rw [Nat.zero_mul]
  | m + 1 => by show n + sz n m = (m + 1) * n; rw [sz_eq n m, Nat.succ_mul]; lib_nat

theorem repE (B : Nat → Nat → R) (n : Nat) : ∀ m j j' i i', i < n → i' < n → j < m → j' < m →
    rep K B n m (j * n + i) (j' * n + i') = K.mul (indK (toSemi K) (decide (j = j'))) (B i i')
  | 0, _, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, j', i, i', hi, hi', hj, hj' => by
    show dsum K B (rep K B n m) n (j * n + i) (j' * n + i') = _
    cases j with
    | zero =>
      cases j' with
      | zero =>
        rw [show 0 * n + i = i by rw [Nat.zero_mul]; lib_nat, show 0 * n + i' = i' by rw [Nat.zero_mul]; lib_nat,
          dsum_lo K B _ n i i' hi hi', decide_eq_true rfl]
        show _ = K.mul K.one _; lib_ring
      | succ j1' =>
        rw [show 0 * n + i = i by rw [Nat.zero_mul]; lib_nat, show (j1' + 1) * n + i' = n + (j1' * n + i') by rw [Nat.succ_mul]; lib_nat,
          dsum_lohi K B _ n i _ hi, decide_eq_false (fun h => Nat.noConfusion h)]
        show _ = K.mul K.zero _; lib_ring
    | succ j1 =>
      cases j' with
      | zero =>
        rw [show (j1 + 1) * n + i = n + (j1 * n + i) by rw [Nat.succ_mul]; lib_nat, show 0 * n + i' = i' by rw [Nat.zero_mul]; lib_nat,
          dsum_hilo K B _ n _ i' hi', decide_eq_false (fun h => Nat.noConfusion h)]
        show _ = K.mul K.zero _; lib_ring
      | succ j1' =>
        rw [show (j1 + 1) * n + i = n + (j1 * n + i) by rw [Nat.succ_mul]; lib_nat,
          show (j1' + 1) * n + i' = n + (j1' * n + i') by rw [Nat.succ_mul]; lib_nat, dsum_hi K B _ n,
          repE B n m j1 j1' i i' hi hi' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hj'),
          LibGS.decide_congr (p := j1 = j1') (q := j1 + 1 = j1' + 1) (fun h => by rw [h]) Nat.succ.inj]

def flatAI (A : Nat → Nat → R) (m : Nat) : Nat → Nat → R := fun p q =>
  K.mul (A (dm m p).1 (dm m q).1) (indK (toSemi K) (decide ((dm m p).2 = (dm m q).2)))

theorem lt_flat (i j n m : Nat) (hi : i < n) (hj : j < m) : i * m + j < m * n := by
  have h1 : i * m + j < i * m + m := Nat.add_lt_add_left hj _
  have h2 : i * m + m ≤ n * m := by rw [show i * m + m = (i + 1) * m by rw [Nat.succ_mul]]; exact Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
  rw [Nat.mul_comm m n]; exact Nat.lt_of_lt_of_le h1 h2

/-- **det(A ⊗ I_m) = (det A)^m.** -/
theorem det_AI (A : Nat → Nat → R) (n' m' : Nat) :
    det K ((m' + 1) * (n' + 1)) (flatAI K A (m' + 1)) = pw K (det K (n' + 1) A) (m' + 1) := by
  let n := n' + 1
  let m := m' + 1
  let ρ : Nat → Nat := fun r => (dm n r).2 * m + (dm n r).1
  let τ : Nat → Nat := fun p => (dm m p).2 * n + (dm m p).1
  have hρ : ∀ r, r < m * n → ρ r < m * n := fun r hr =>
    lt_flat _ _ n m (dm_inv n' r).2 (dm_lt n' m r hr)
  have hτρ : ∀ r, r < m * n → τ (ρ r) = r := by
    intro r hr
    show (dm m ((dm n r).2 * m + (dm n r).1)).2 * n + (dm m ((dm n r).2 * m + (dm n r).1)).1 = r
    rw [dm_spec m' (dm n r).2 (dm n r).1 (dm_lt n' m r hr)]
    exact (dm_inv n' r).1
  rw [← LibPermConj.det_conj K (m * n) ρ τ hρ hτρ (flatAI K A m)]
  rw [← det_rep K A n m, sz_eq]
  apply det_ext K (m * n); intro r s hr hs
  have hr' := dm_inv n' r
  have hs' := dm_inv n' s
  show K.mul (A (dm m (ρ r)).1 (dm m (ρ s)).1) (indK (toSemi K) (decide ((dm m (ρ r)).2 = (dm m (ρ s)).2))) = rep K A n m r s
  show K.mul (A (dm m ((dm n r).2 * m + (dm n r).1)).1 (dm m ((dm n s).2 * m + (dm n s).1)).1)
      (indK (toSemi K) (decide ((dm m ((dm n r).2 * m + (dm n r).1)).2 = (dm m ((dm n s).2 * m + (dm n s).1)).2))) = rep K A n m r s
  rw [dm_spec m' (dm n r).2 (dm n r).1 (dm_lt n' m r hr), dm_spec m' (dm n s).2 (dm n s).1 (dm_lt n' m s hs)]
  rw [show rep K A n m r s = rep K A n m ((dm n r).1 * n + (dm n r).2) ((dm n s).1 * n + (dm n s).2) by rw [hr'.1, hs'.1],
    repE K A n m _ _ _ _ hr'.2 hs'.2 (dm_lt n' m r hr) (dm_lt n' m s hs)]
  exact K.mul_comm _ _

end LibKronIdDet

#print axioms LibKronIdDet.sz_eq
#print axioms LibKronIdDet.repE
#print axioms LibKronIdDet.det_AI

#print axioms LibKronIdDet.lt_flat
