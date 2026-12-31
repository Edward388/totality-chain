/-
  lib/KronDsum.lean — T46 shared library, cycle 512 (G176): distributivity of tensor product over direct sum (local factors).

  Any commutative ring, A (n×n), B (k×k), C (m×m, m = m'+1), F = fl m ((A ⊕ B) ⊗ C):
    dm_ge         n·m ≤ p ⇒ n ≤ ⌊p/m⌋ (dm of DivModOwn)
    dm_shift      dm (n·m + p) = (n + ⌊p/m⌋, p mod m)
    kron_dsum_euler   det(I − xF) = det(I − x·fl(A⊗C)) · det(I − x·fl(B⊗C))
  (L((π ⊕ π') × σ) = L(π × σ) L(π' × σ). After flattening, F is block diagonal, so BlockEuler applies.)
  Lean 4 core only, no axioms.
-/
import lib.CompLocal

namespace LibKronDsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibDivModOwn

variable {R : Type} (K : CRing R)

theorem add_mul' (a c : Nat) : ∀ b, (a + b) * c = a * c + b * c
  | 0 => by rw [Nat.zero_mul]; rfl
  | b + 1 => by
    show (a + b).succ * c = a * c + b.succ * c
    rw [Nat.succ_mul, Nat.succ_mul, add_mul' a c b, Nat.add_assoc]

theorem dm_ge (m' n p : Nat) (hp : n * (m' + 1) ≤ p) : n ≤ (dm (m' + 1) p).1 := by
  have ⟨h1, h2⟩ := dm_inv m' p
  cases Nat.decLe n (dm (m' + 1) p).1 with
  | isTrue h => exact h
  | isFalse h =>
    have hl : (dm (m' + 1) p).1 + 1 ≤ n := Nat.lt_of_not_le h
    have a : p < ((dm (m' + 1) p).1 + 1) * (m' + 1) := by
      rw [Nat.succ_mul]
      exact Eq.subst (motive := fun t => t < (dm (m' + 1) p).1 * (m' + 1) + (m' + 1)) h1 (Nat.add_lt_add_left h2 _)
    exact absurd (Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right _ hl)) (Nat.not_lt_of_le hp)

theorem dm_shift (m' n p : Nat) : dm (m' + 1) (n * (m' + 1) + p) = (n + (dm (m' + 1) p).1, (dm (m' + 1) p).2) := by
  have ⟨h1, h2⟩ := dm_inv m' p
  have e : n * (m' + 1) + p = (n + (dm (m' + 1) p).1) * (m' + 1) + (dm (m' + 1) p).2 := by
    rw [add_mul', Nat.add_assoc, h1]
  rw [e, dm_spec m' _ _ h2]

/-- **L((π ⊕ π') × σ) = L(π × σ) L(π' × σ).** -/
theorem kron_dsum_euler (n k m' : Nat) (A B C : Nat → Nat → R) (x : R) :
    det K ((n + k) * (m' + 1)) (imx K (fl (m' + 1) (kron K (dsum K A B n) C)) x)
      = K.mul (det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K A C)) x))
          (det K (k * (m' + 1)) (imx K (fl (m' + 1) (kron K B C)) x)) := by
  rw [add_mul', LibBlockEuler.block_euler K (n * (m' + 1)) (k * (m' + 1)) _ x (fun p q hp _ hq => by
    show K.mul (dsum K A B n (dm (m' + 1) p).1 (dm (m' + 1) q).1) _ = K.zero
    show K.mul (cond (Nat.blt (dm (m' + 1) p).1 n) _ (cond (Nat.blt (dm (m' + 1) q).1 n) K.zero _)) _ = K.zero
    rw [LibDetAlt.blt_false (dm_ge m' n p hp), LibDetAlt.blt_true (dm_lt m' n q hq)]
    show K.mul K.zero _ = K.zero; lib_ring)]
  have e1 : det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K (dsum K A B n) C)) x)
      = det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K A C)) x) :=
    det_ext K _ _ _ (fun p q hp hq => by
      show K.add (idM K p q) (K.neg (K.mul x (K.mul (cond (Nat.blt (dm (m' + 1) p).1 n)
        (cond (Nat.blt (dm (m' + 1) q).1 n) (A (dm (m' + 1) p).1 (dm (m' + 1) q).1) K.zero) _) _))) = _
      rw [LibDetAlt.blt_true (dm_lt m' n p hp), LibDetAlt.blt_true (dm_lt m' n q hq)]; rfl)
  have e2 : det K (k * (m' + 1)) (imx K (fun p q => fl (m' + 1) (kron K (dsum K A B n) C) (n * (m' + 1) + p) (n * (m' + 1) + q)) x)
      = det K (k * (m' + 1)) (imx K (fl (m' + 1) (kron K B C)) x) :=
    det_ext K _ _ _ (fun p q _ _ => by
      show K.add (indK (toSemi K) (decide (p = q)))
          (K.neg (K.mul x (K.mul (dsum K A B n (dm (m' + 1) (n * (m' + 1) + p)).1 (dm (m' + 1) (n * (m' + 1) + q)).1)
            (C (dm (m' + 1) (n * (m' + 1) + p)).2 (dm (m' + 1) (n * (m' + 1) + q)).2))))
        = K.add (indK (toSemi K) (decide (p = q))) (K.neg (K.mul x (K.mul (B (dm (m' + 1) p).1 (dm (m' + 1) q).1)
            (C (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
      rw [dm_shift, dm_shift, LibDsumPow.dsum_hi])
  rw [e1, e2]

end LibKronDsum

#print axioms LibKronDsum.dm_ge
#print axioms LibKronDsum.dm_shift
#print axioms LibKronDsum.kron_dsum_euler

#print axioms LibKronDsum.add_mul'
