/-
  lib/DetKron.lean — T46 shared library: Kronecker products of eigenvectors on a flattened index t = n·i + j
  (agent1 LGL TowerExists: α + β and α β are roots of explicit determinants once α, β are).
  With dv/md from lib/ModN (axiom-free division with remainder):
    sum_flat        Σ_(t < n m) f t = Σ_(i<m) Σ_(j<n) f(n i + j)
    dv_lt           t < n m ⇒ dv n t < m
    kl M = M ⊗ I,  kr N = I ⊗ N,  vv u w = u ⊗ w
    kl_eig          M u = α u ⇒ (M ⊗ I)(u ⊗ w) = α (u ⊗ w)
    kr_eig          N w = β w ⇒ (I ⊗ N)(u ⊗ w) = β (u ⊗ w)
    det_sum_alg, det_prod_alg   u_0 = w_0 = 1 ⇒ det((α+β)I − (M⊗I + I⊗N)) = 0, det(αβ I − (M⊗I)(I⊗N)) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetCompanion
import lib.ModN

namespace LibDetKron
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetTrick LibMod

variable {R : Type} (K : CRing R)

theorem sum_flat (n : Nat) (f : Nat → R) : ∀ m, sum (toSemi K) f (rng (n * m))
    = sum (toSemi K) (fun i => sum (toSemi K) (fun j => f (n * i + j)) (rng n)) (rng m)
  | 0 => rfl
  | m + 1 => by
    show sum (toSemi K) f (rng (n * m + n)) = _
    rw [sum_rng_add, sum_rng_succ, sum_flat n f m]

theorem dv_lt (n m t : Nat) (ht : t < n * m) : dv n t < m := by
  cases Nat.lt_or_ge (dv n t) m with
  | inl h => exact h
  | inr h =>
    have h1 : n * m ≤ n * dv n t := Nat.mul_le_mul_left n h
    have h2 : n * dv n t ≤ t := by
      have e := spec n t
      exact Nat.le_trans (Nat.le_add_right _ (md n t)) (Nat.le_of_eq e.symm)
    exact absurd (Nat.lt_of_lt_of_le ht (Nat.le_trans h1 h2)) (Nat.lt_irrefl t)

def kl (n : Nat) (M : Nat → Nat → R) (t s : Nat) : R := K.mul (M (dv n t) (dv n s)) (idM K (md n t) (md n s))
def kr (n : Nat) (N : Nat → Nat → R) (t s : Nat) : R := K.mul (idM K (dv n t) (dv n s)) (N (md n t) (md n s))
def vv (n : Nat) (u w : Nat → R) (t : Nat) : R := K.mul (u (dv n t)) (w (md n t))

theorem dec (n i j : Nat) (hj : j < n) : md n (n * i + j) = j ∧ dv n (n * i + j) = i := md_unique hj rfl

/-- **(M ⊗ I)(u ⊗ w) = α (u ⊗ w).** -/
theorem kl_eig (n m : Nat) (hn : 0 < n) (M : Nat → Nat → R) (u w : Nat → R) (α : R)
    (hM : ∀ i, i < m → mv K m M u i = K.mul α (u i)) :
    ∀ t, t < n * m → mv K (n * m) (kl K n M) (vv K n u w) t = K.mul α (vv K n u w t) := by
  intro t ht
  have hj : md n t < n := md_lt hn t
  have hi : dv n t < m := dv_lt n m t ht
  refine (sum_flat K n (fun s => K.mul (kl K n M t s) (vv K n u w s)) m).trans ?_
  have inner : ∀ i, i ∈ rng m → sum (toSemi K) (fun j => K.mul (kl K n M t (n * i + j)) (vv K n u w (n * i + j))) (rng n)
      = K.mul (w (md n t)) (K.mul (M (dv n t) i) (u i)) := by
    intro i _
    refine (sum_ext_mem (toSemi K) _ (fun j => K.mul (K.mul (M (dv n t) i) (u i)) (K.mul (idM K (md n t) j) (w j))) (rng n)
      (fun j hj' => ?_)).trans ?_
    · have d := dec n i j (LibBinom.mem_rng hj')
      show K.mul (K.mul (M (dv n t) (dv n (n * i + j))) (idM K (md n t) (md n (n * i + j))))
        (K.mul (u (dv n (n * i + j))) (w (md n (n * i + j)))) = _
      rw [d.1, d.2]; lib_ring
    · refine (mul_sum (toSemi K) (K.mul (M (dv n t) i) (u i)) (fun j => K.mul (idM K (md n t) j) (w j)) _).symm.trans ?_
      show K.mul (K.mul (M (dv n t) i) (u i)) (sum (toSemi K) (fun j => K.mul (idM K (md n t) j) (w j)) (rng n)) = _
      rw [sum_idM K n w (md n t) hj]; lib_ring
  refine (sum_ext_mem (toSemi K) _ _ (rng m) inner).trans ?_
  refine (mul_sum (toSemi K) (w (md n t)) (fun i => K.mul (M (dv n t) i) (u i)) _).symm.trans ?_
  show K.mul (w (md n t)) (mv K m M u (dv n t)) = K.mul α (K.mul (u (dv n t)) (w (md n t)))
  rw [hM _ hi]; lib_ring

/-- **(I ⊗ N)(u ⊗ w) = β (u ⊗ w).** -/
theorem kr_eig (n m : Nat) (hn : 0 < n) (N : Nat → Nat → R) (u w : Nat → R) (β : R)
    (hN : ∀ j, j < n → mv K n N w j = K.mul β (w j)) :
    ∀ t, t < n * m → mv K (n * m) (kr K n N) (vv K n u w) t = K.mul β (vv K n u w t) := by
  intro t ht
  have hj : md n t < n := md_lt hn t
  have hi : dv n t < m := dv_lt n m t ht
  refine (sum_flat K n (fun s => K.mul (kr K n N t s) (vv K n u w s)) m).trans ?_
  have inner : ∀ i, i ∈ rng m → sum (toSemi K) (fun j => K.mul (kr K n N t (n * i + j)) (vv K n u w (n * i + j))) (rng n)
      = K.mul (K.mul (idM K (dv n t) i) (u i)) (K.mul β (w (md n t))) := by
    intro i _
    refine (sum_ext_mem (toSemi K) _ (fun j => K.mul (K.mul (idM K (dv n t) i) (u i)) (K.mul (N (md n t) j) (w j))) (rng n)
      (fun j hj' => ?_)).trans ?_
    · have d := dec n i j (LibBinom.mem_rng hj')
      show K.mul (K.mul (idM K (dv n t) (dv n (n * i + j))) (N (md n t) (md n (n * i + j))))
        (K.mul (u (dv n (n * i + j))) (w (md n (n * i + j)))) = _
      rw [d.1, d.2]; lib_ring
    · refine (mul_sum (toSemi K) (K.mul (idM K (dv n t) i) (u i)) (fun j => K.mul (N (md n t) j) (w j)) _).symm.trans ?_
      show K.mul (K.mul (idM K (dv n t) i) (u i)) (mv K n N w (md n t)) = _
      rw [hN _ hj]
  refine (sum_ext_mem (toSemi K) _ (fun i => K.mul (K.mul β (w (md n t))) (K.mul (idM K (dv n t) i) (u i))) (rng m)
    (fun i hi' => (inner i hi').trans (by lib_ring))).trans ?_
  refine (mul_sum (toSemi K) (K.mul β (w (md n t))) (fun i => K.mul (idM K (dv n t) i) (u i)) _).symm.trans ?_
  show K.mul (K.mul β (w (md n t))) (sum (toSemi K) (fun i => K.mul (idM K (dv n t) i) (u i)) (rng m))
    = K.mul β (K.mul (u (dv n t)) (w (md n t)))
  rw [sum_idM K m u (dv n t) hi]; lib_ring

theorem vv_zero (n : Nat) (hn : 0 < n) (u w : Nat → R) (hu : u 0 = K.one) (hw : w 0 = K.one) : vv K n u w 0 = K.one := by
  have d := dec n 0 0 hn
  show K.mul (u (dv n 0)) (w (md n 0)) = K.one
  have e1 : dv n 0 = 0 := d.2
  have e2 : md n 0 = 0 := d.1
  rw [e1, e2, hu, hw]; lib_ring

/-- **α + β is a root of det(xI − (M ⊗ I + I ⊗ N)).** -/
theorem det_sum_alg (n m : Nat) (M N : Nat → Nat → R) (u w : Nat → R) (α β : R)
    (hM : ∀ i, i < m + 1 → mv K (m + 1) M u i = K.mul α (u i)) (hN : ∀ j, j < n + 1 → mv K (n + 1) N w j = K.mul β (w j))
    (hu : u 0 = K.one) (hw : w 0 = K.one) :
    det K ((n + 1) * (m + 1)) (shiftM K (K.add α β) (fun a b => K.add (kl K (n + 1) M a b) (kr K (n + 1) N a b))) = K.zero := by
  have hpos : (n + 1) * (m + 1) = (n * m + n + m) + 1 := by lib_nat
  have h1 := kl_eig K (n + 1) (m + 1) (Nat.succ_pos n) M u w α hM
  have h2 := kr_eig K (n + 1) (m + 1) (Nat.succ_pos n) N u w β hN
  rw [hpos] at h1 h2 ⊢
  exact det_add K _ _ _ α β (vv K (n + 1) u w) h1 h2 (vv_zero K (n + 1) (Nat.succ_pos n) u w hu hw)

/-- **α β is a root of det(xI − (M ⊗ I)(I ⊗ N)).** -/
theorem det_prod_alg (n m : Nat) (M N : Nat → Nat → R) (u w : Nat → R) (α β : R)
    (hM : ∀ i, i < m + 1 → mv K (m + 1) M u i = K.mul α (u i)) (hN : ∀ j, j < n + 1 → mv K (n + 1) N w j = K.mul β (w j))
    (hu : u 0 = K.one) (hw : w 0 = K.one) :
    det K ((n + 1) * (m + 1)) (shiftM K (K.mul α β)
      (mmul (toSemi K) ((n + 1) * (m + 1)) (kl K (n + 1) M) (kr K (n + 1) N))) = K.zero := by
  have hpos : (n + 1) * (m + 1) = (n * m + n + m) + 1 := by lib_nat
  have h1 := kl_eig K (n + 1) (m + 1) (Nat.succ_pos n) M u w α hM
  have h2 := kr_eig K (n + 1) (m + 1) (Nat.succ_pos n) N u w β hN
  rw [hpos] at h1 h2 ⊢
  exact det_mul_eig K _ _ _ α β (vv K (n + 1) u w) h1 h2 (vv_zero K (n + 1) (Nat.succ_pos n) u w hu hw)

end LibDetKron

#print axioms LibDetKron.sum_flat
#print axioms LibDetKron.dv_lt
#print axioms LibDetKron.dec
#print axioms LibDetKron.kl_eig
#print axioms LibDetKron.kr_eig
#print axioms LibDetKron.vv_zero
#print axioms LibDetKron.det_sum_alg
#print axioms LibDetKron.det_prod_alg
