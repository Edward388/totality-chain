/-
  lib/EulerSum.lean — T46 shared library, cycle 453 (G121): multiplicativity of local factors (direct sum).

  Any commutative ring, A (n×n), B (m×m):
    dsum A B n      A ⊕ B  ((n+m)×(n+m) block diagonal)
    imx A x         I − xA
    det_dsum_euler  det(I − x(A ⊕ B)) = det(I − xA) · det(I − xB)
  (DetBlock.det_block; direct sum of isobaric representations ↔ product of L-functions.)
  Lean 4 core only, no axioms.
-/
import lib.TensorEuler

namespace LibEulerSum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R)

def dsum (A B : Nat → Nat → R) (n : Nat) : Nat → Nat → R := fun i j =>
  cond (Nat.blt i n) (cond (Nat.blt j n) (A i j) K.zero) (cond (Nat.blt j n) K.zero (B (i - n) (j - n)))

def imx (A : Nat → Nat → R) (x : R) : Nat → Nat → R := fun i j => K.add (idM K i j) (K.neg (K.mul x (A i j)))

theorem add_cancel : ∀ (n i j : Nat), n + i = n + j → i = j
  | 0, i, j, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, i, j, h => add_cancel n i j (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

/-- **det(I − x(A ⊕ B)) = det(I − xA) det(I − xB).** -/
theorem det_dsum_euler (A B : Nat → Nat → R) (n m : Nat) (x : R) :
    det K (n + m) (imx K (dsum K A B n) x) = K.mul (det K n (imx K A x)) (det K m (imx K B x)) := by
  rw [LibDetBlock.det_block K m n _ (fun i j hi _ hj => by
    show K.add (indK (toSemi K) (decide (i = j))) (K.neg (K.mul x (cond (Nat.blt i n) _ (cond (Nat.blt j n) K.zero _)))) = K.zero
    rw [LibDetAlt.blt_false hi, LibDetAlt.blt_true hj,
      decide_eq_false (fun (e : i = j) => by subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hj hi))]
    show K.add K.zero (K.neg (K.mul x K.zero)) = K.zero; lib_ring)]
  have e1 : det K n (imx K (dsum K A B n) x) = det K n (imx K A x) :=
    det_ext K n _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (cond (Nat.blt i n) (cond (Nat.blt j n) (A i j) K.zero) _))) = _
      rw [LibDetAlt.blt_true hi, LibDetAlt.blt_true hj]; rfl)
  have e2 : det K m (fun i j => imx K (dsum K A B n) x (n + i) (n + j)) = det K m (imx K B x) :=
    det_ext K m _ _ (fun i j _ _ => by
      show K.add (indK (toSemi K) (decide (n + i = n + j)))
        (K.neg (K.mul x (cond (Nat.blt (n + i) n) _ (cond (Nat.blt (n + j) n) K.zero (B (n + i - n) (n + j - n))))))
        = K.add (indK (toSemi K) (decide (i = j))) (K.neg (K.mul x (B i j)))
      rw [LibDetAlt.blt_false (Nat.le_add_right n i), LibDetAlt.blt_false (Nat.le_add_right n j),
        LibNatSub.add_sub_l, LibNatSub.add_sub_l,
        LibGS.decide_congr (p := n + i = n + j) (q := i = j) (add_cancel n i j) (fun h => by rw [h])]
      rfl)
  rw [e1, e2]

end LibEulerSum

#print axioms LibEulerSum.add_cancel
#print axioms LibEulerSum.det_dsum_euler
