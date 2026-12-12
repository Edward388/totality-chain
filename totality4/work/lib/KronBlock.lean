/-
  lib/KronBlock.lean — T46 shared library, cycle 518 (G184, G187): block upper triangular and tensor, power traces of direct-sum tensors.

  Any commutative ring, C (m×m, m = m'+1):
    kron_block_euler   M ((n+k)×(n+k)) block upper triangular ⇒ L(M⊗C) = L(M|_n ⊗ C) · L(B⊗C),  B_{st} = M_{n+s, n+t}
    kron_dsum_psum     tr(fl(A⊗(B⊕C)))^k = tr A^k · (tr B^k + tr C^k)
  (The flattened M⊗C is block upper triangular (dm_ge, dm_lt), so BlockEuler applies; the second is KronPowFlat + DsumPow.)
  Lean 4 core only, no axioms.
-/
import lib.TriEuler

namespace LibKronBlock
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibDivModOwn LibKronDsum

variable {R : Type} (K : CRing R)

/-- **L(M⊗C) = L(M|_n ⊗ C) L(B⊗C)** (M block upper triangular). -/
theorem kron_block_euler (n k m' : Nat) (M C : Nat → Nat → R) (x : R)
    (hM : ∀ i j, n ≤ i → i < n + k → j < n → M i j = K.zero) :
    det K ((n + k) * (m' + 1)) (imx K (fl (m' + 1) (kron K M C)) x)
      = K.mul (det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K M C)) x))
          (det K (k * (m' + 1)) (imx K (fl (m' + 1) (kron K (fun i j => M (n + i) (n + j)) C)) x)) := by
  rw [add_mul', LibBlockEuler.block_euler K (n * (m' + 1)) (k * (m' + 1)) _ x (fun p q hp hp' hq => by
    show K.mul (M (dm (m' + 1) p).1 (dm (m' + 1) q).1) _ = K.zero
    rw [hM _ _ (dm_ge m' n p hp) (dm_lt m' (n + k) p (by rw [add_mul']; exact hp')) (dm_lt m' n q hq)]
    lib_ring)]
  have e2 : det K (k * (m' + 1)) (imx K (fun p q => fl (m' + 1) (kron K M C) (n * (m' + 1) + p) (n * (m' + 1) + q)) x)
      = det K (k * (m' + 1)) (imx K (fl (m' + 1) (kron K (fun i j => M (n + i) (n + j)) C)) x) :=
    det_ext K _ _ _ (fun p q _ _ => by
      show K.add (indK (toSemi K) (decide (p = q)))
          (K.neg (K.mul x (K.mul (M (dm (m' + 1) (n * (m' + 1) + p)).1 (dm (m' + 1) (n * (m' + 1) + q)).1)
            (C (dm (m' + 1) (n * (m' + 1) + p)).2 (dm (m' + 1) (n * (m' + 1) + q)).2))))
        = K.add (indK (toSemi K) (decide (p = q))) (K.neg (K.mul x (K.mul (M (n + (dm (m' + 1) p).1) (n + (dm (m' + 1) q).1))
            (C (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
      rw [dm_shift, dm_shift])
  rw [e2]

/-- **tr(A⊗(B⊕C))^k = tr A^k (tr B^k + tr C^k).** -/
theorem kron_dsum_psum (n' b' c' : Nat) (A B C : Nat → Nat → R) (k : Nat) :
    trace (toSemi K) (((b' + 1) + (c' + 1)) * (n' + 1))
        (mpow (toSemi K) (((b' + 1) + (c' + 1)) * (n' + 1)) (fl ((b' + 1) + (c' + 1)) (kron K A (dsum K B C (b' + 1)))) k)
      = K.mul (trace (toSemi K) (n' + 1) (mpow (toSemi K) (n' + 1) A k))
          (K.add (trace (toSemi K) (b' + 1) (mpow (toSemi K) (b' + 1) B k)) (trace (toSemi K) (c' + 1) (mpow (toSemi K) (c' + 1) C k))) := by
  rw [show (b' + 1) + (c' + 1) = (b' + c' + 1) + 1 by lib_nat, LibKronPowFlat.tr_fl_pow,
    show (b' + c' + 1) + 1 = (b' + 1) + (c' + 1) by lib_nat, LibDsumPow.tr_dsum_pow]

end LibKronBlock

#print axioms LibKronBlock.kron_block_euler
#print axioms LibKronBlock.kron_dsum_psum
