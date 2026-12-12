/-
  lib/KronDetGen.lean — T46 shared library, cycle 481 (G128c): general Kronecker determinant det(A⊗B) = (det A)^m (det B)^n.

  Any commutative ring, A (n×n), B (m×m), n = n'+1, m = m'+1, flattening p ↦ (dm m p) = (i, j):
    fl m X          flattening of the pair-indexed X
    flat_sum        Σ_{p < m·n} f p = Σ_{a<n} Σ_{b<m} f(a·m + b)
    fl_mul          fl(X) · fl(Y) = fl(pmul X Y)            (entries, p, q < m·n)
    det_kron        det fl(A⊗B) = (det A)^m (det B)^n
  (fl(A⊗B) = fl(A⊗I) fl(I⊗B) (KronFactor.factor), det(A⊗I) = (det A)^m (KronIdDet), I⊗B = block diagonal (RepDet).)
  Lean 4 core only, no axioms.
-/
import lib.KronIdDet

namespace LibKronDetGen
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibRepDet LibKronIdDet

variable {R : Type} (K : CRing R)

def fl (m : Nat) (X : Nat → Nat → Nat → Nat → R) : Nat → Nat → R := fun p q =>
  X (dm m p).1 (dm m p).2 (dm m q).1 (dm m q).2

theorem flat_sum (m : Nat) (f : Nat → R) : ∀ n,
    sum (toSemi K) f (rng (m * n)) = sum (toSemi K) (fun a => sum (toSemi K) (fun b => f (a * m + b)) (rng m)) (rng n)
  | 0 => rfl
  | n + 1 => by
    rw [show m * (n + 1) = m * n + m by rw [Nat.mul_succ], LibDsumPow.split_nm, flat_sum m f n, LibDetRankOne.sum_snoc]
    rw [show (fun t => f (m * n + t)) = (fun b => f (n * m + b)) from by rw [Nat.mul_comm m n]]

theorem fl_mul (n' m' : Nat) (X Y : Nat → Nat → Nat → Nat → R) (p q : Nat) :
    mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) X) (fl (m' + 1) Y) p q
      = fl (m' + 1) (pmul K (n' + 1) (m' + 1) X Y) p q := by
  show sum (toSemi K) (fun l => K.mul (fl (m' + 1) X p l) (fl (m' + 1) Y l q)) (rng ((m' + 1) * (n' + 1))) = _
  rw [flat_sum]
  exact sum_ext (toSemi K) _ _ (fun a => sum_ext_mem (toSemi K) _ _ (rng (m' + 1)) (fun b hb => by
    show K.mul (X _ _ (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).2)
        (Y (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).2 _ _) = _
    rw [dm_spec m' a b (LibBinom.mem_rng hb)])) _

/-- **det(A⊗B) = (det A)^m (det B)^n.** -/
theorem det_kron (A B : Nat → Nat → R) (n' m' : Nat) :
    det K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B))
      = K.mul (pw K (det K (n' + 1) A) (m' + 1)) (pw K (det K (m' + 1) B) (n' + 1)) := by
  let N := (m' + 1) * (n' + 1)
  have hfac : det K N (fl (m' + 1) (kron K A B))
      = det K N (mmul (toSemi K) N (fl (m' + 1) (kron K A (ident (toSemi K)))) (fl (m' + 1) (kron K (ident (toSemi K)) B))) := by
    apply det_ext K N; intro p q hp hq
    rw [fl_mul K n' m']
    exact (LibKronFactor.factor K (n' + 1) (m' + 1) A B _ _ _ _ (dm_lt m' (n' + 1) q (by rw [Nat.mul_comm]; exact hq))
      (dm_inv m' p).2).symm
  rw [hfac]
  refine Eq.trans (LibDetMul.det_mul K N _ _) ?_
  have h1 : det K N (fl (m' + 1) (kron K A (ident (toSemi K)))) = pw K (det K (n' + 1) A) (m' + 1) := by
    have := det_AI K A n' m'
    exact this
  have h2 : det K N (fl (m' + 1) (kron K (ident (toSemi K)) B)) = pw K (det K (m' + 1) B) (n' + 1) := by
    rw [← det_rep K B (m' + 1) (n' + 1), sz_eq, Nat.mul_comm (n' + 1) (m' + 1)]
    apply det_ext K N; intro p q hp hq
    have hp' := dm_inv m' p
    have hq' := dm_inv m' q
    show K.mul (indK (toSemi K) (decide ((dm (m' + 1) p).1 = (dm (m' + 1) q).1))) (B (dm (m' + 1) p).2 (dm (m' + 1) q).2) = _
    rw [show rep K B (m' + 1) (n' + 1) p q
        = rep K B (m' + 1) (n' + 1) ((dm (m' + 1) p).1 * (m' + 1) + (dm (m' + 1) p).2) ((dm (m' + 1) q).1 * (m' + 1) + (dm (m' + 1) q).2) by
      rw [hp'.1, hq'.1]]
    rw [repE K B (m' + 1) (n' + 1) _ _ _ _ hp'.2 hq'.2 (dm_lt m' (n' + 1) p (by rw [Nat.mul_comm]; exact hp))
      (dm_lt m' (n' + 1) q (by rw [Nat.mul_comm]; exact hq))]
  rw [h1, h2]

end LibKronDetGen

#print axioms LibKronDetGen.flat_sum
#print axioms LibKronDetGen.fl_mul
#print axioms LibKronDetGen.det_kron
