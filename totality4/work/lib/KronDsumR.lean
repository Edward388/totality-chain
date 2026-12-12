/-
  lib/KronDsumR.lean — T46 shared library, cycle 516 (G178): commutativity and right distributivity of tensor local factors.

  Any commutative ring, A (n×n), B (m×m), n = n'+1, m = m'+1:
    kron_comm_euler   det(I − x·fl_m(A⊗B)) = det(I − x·fl_n(B⊗A))       (PermConj, σ(b·n + a) = a·m + b)
    kron_dsumR_euler  det(I − x·fl(A⊗(B⊕C))) = det(I − x·fl(A⊗B)) · det(I − x·fl(A⊗C))
  (L(π × (σ ⊕ σ')) = L(π × σ) L(π × σ'); from the left distributivity KronDsum and commutativity.)
  Lean 4 core only, no axioms.
-/
import lib.BlockPow

namespace LibKronDsumR
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibDivModOwn

variable {R : Type} (K : CRing R)

/-- **L(π × σ) = L(σ × π)** (swapping the flattening order). -/
theorem kron_comm_euler (n' m' : Nat) (A B : Nat → Nat → R) (x : R) :
    det K ((n' + 1) * (m' + 1)) (imx K (fl (m' + 1) (kron K A B)) x)
      = det K ((m' + 1) * (n' + 1)) (imx K (fl (n' + 1) (kron K B A)) x) := by
  rw [Nat.mul_comm (n' + 1) (m' + 1)]
  let N := (m' + 1) * (n' + 1)
  let σ : Nat → Nat := fun r => (dm (n' + 1) r).2 * (m' + 1) + (dm (n' + 1) r).1
  let τ : Nat → Nat := fun s => (dm (m' + 1) s).2 * (n' + 1) + (dm (m' + 1) s).1
  have hb : ∀ r, r < N → (dm (n' + 1) r).1 < m' + 1 := fun r hr => dm_lt n' (m' + 1) r hr
  have hσ : ∀ r, r < N → σ r < N := fun r hr =>
    LibKronIdDet.lt_flat _ _ (n' + 1) (m' + 1) (dm_inv n' r).2 (hb r hr)
  have hσd : ∀ r, r < N → dm (m' + 1) (σ r) = ((dm (n' + 1) r).2, (dm (n' + 1) r).1) := fun r hr =>
    dm_spec m' _ _ (hb r hr)
  have hτσ : ∀ r, r < N → τ (σ r) = r := fun r hr => by
    show (dm (m' + 1) (σ r)).2 * (n' + 1) + (dm (m' + 1) (σ r)).1 = r
    rw [hσd r hr]; exact (dm_inv n' r).1
  rw [← LibPermConj.det_conj K N σ τ hσ hτσ (imx K (fl (m' + 1) (kron K A B)) x)]
  apply det_ext K N; intro r s hr hs
  show K.add (indK (toSemi K) (decide (σ r = σ s)))
      (K.neg (K.mul x (K.mul (A (dm (m' + 1) (σ r)).1 (dm (m' + 1) (σ s)).1) (B (dm (m' + 1) (σ r)).2 (dm (m' + 1) (σ s)).2))))
    = K.add (indK (toSemi K) (decide (r = s)))
      (K.neg (K.mul x (K.mul (B (dm (n' + 1) r).1 (dm (n' + 1) s).1) (A (dm (n' + 1) r).2 (dm (n' + 1) s).2))))
  rw [hσd r hr, hσd s hs,
    LibGS.decide_congr (p := σ r = σ s) (q := r = s)
      (fun h => by rw [← hτσ r hr, h, hτσ s hs]) (fun h => by rw [h])]
  show K.add _ (K.neg (K.mul x (K.mul (A (dm (n' + 1) r).2 (dm (n' + 1) s).2) (B (dm (n' + 1) r).1 (dm (n' + 1) s).1)))) = _
  lib_ring

/-- **L(π × (σ ⊕ σ')) = L(π × σ) L(π × σ').** -/
theorem kron_dsumR_euler (n' b' c' : Nat) (A B C : Nat → Nat → R) (x : R) :
    det K ((n' + 1) * ((b' + 1) + (c' + 1))) (imx K (fl ((b' + 1) + (c' + 1)) (kron K A (dsum K B C (b' + 1)))) x)
      = K.mul (det K ((n' + 1) * (b' + 1)) (imx K (fl (b' + 1) (kron K A B)) x))
          (det K ((n' + 1) * (c' + 1)) (imx K (fl (c' + 1) (kron K A C)) x)) := by
  rw [show (b' + 1) + (c' + 1) = (b' + c' + 1) + 1 by lib_nat, kron_comm_euler K n' (b' + c' + 1),
    show (b' + c' + 1) + 1 = (b' + 1) + (c' + 1) by lib_nat, LibKronDsum.kron_dsum_euler K (b' + 1) (c' + 1) n',
    kron_comm_euler K n' b', kron_comm_euler K n' c']

end LibKronDsumR

#print axioms LibKronDsumR.kron_comm_euler
#print axioms LibKronDsumR.kron_dsumR_euler
