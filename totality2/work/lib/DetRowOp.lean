/-
  lib/DetRowOp.lean — T46 shared library, cycle 279: invariance under row addition.

    det_eq_rows'    i ≠ k (both < n), row i = row k ⇒ det = 0        (either order)
    det_row_op      B is A with c·(row i) added to row k (i ≠ k) ⇒ det B = det A
  (Third operation of Gaussian elimination; DetRow (multilinear) + DetAlt3 (alternating).)
  Lean 4 core only, no axioms.
-/
import lib.DetAlt3

namespace LibDetRowOp
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetRow LibDetAlt3

variable {R : Type} (K : CRing R)

theorem det_eq_rows' (n : Nat) (A : Nat → Nat → R) (i k : Nat) (hik : i ≠ k) (hi : i < n) (hk : k < n)
    (h : ∀ j, A i j = A k j) : det K n A = K.zero := by
  cases Nat.lt_or_ge i k with
  | inl l =>
    obtain ⟨d, e⟩ := LibNatSub.le_ex (show i + 1 ≤ k from l)
    rw [e] at hk h; exact det_eq_rows K n d A i hk h
  | inr g =>
    have l : k < i := Nat.lt_of_le_of_ne g (fun e => hik e.symm)
    obtain ⟨d, e⟩ := LibNatSub.le_ex (show k + 1 ≤ i from l)
    rw [e] at hi h; exact det_eq_rows K n d A k hi (fun j => (h j).symm)

/-- **Adding c·(row i) to row k leaves det unchanged.** -/
theorem det_row_op (n : Nat) (A B : Nat → Nat → R) (i k : Nat) (c : R) (hik : i ≠ k) (hi : i < n) (hk : k < n)
    (hB : ∀ j, B k j = K.add (A k j) (K.mul c (A i j))) (hO : ∀ r j, r ≠ k → B r j = A r j) : det K n B = det K n A := by
  -- C: row k = c·A i, D: row k = A i
  let D : Nat → Nat → R := fun r j => cond (Nat.beq r k) (A i j) (A r j)
  let C : Nat → Nat → R := fun r j => cond (Nat.beq r k) (K.mul c (A i j)) (A r j)
  have hDk : ∀ j, D k j = A i j := fun j => by show cond (Nat.beq k k) _ _ = _; rw [LibMod.beq_self]; rfl
  have hCk : ∀ j, C k j = K.mul c (A i j) := fun j => by show cond (Nat.beq k k) _ _ = _; rw [LibMod.beq_self]; rfl
  have hDo : ∀ r j, r ≠ k → D r j = A r j := fun r j hr => by show cond (Nat.beq r k) _ _ = _; rw [LibDetAlt.beq_ne hr]; rfl
  have hCo : ∀ r j, r ≠ k → C r j = A r j := fun r j hr => by show cond (Nat.beq r k) _ _ = _; rw [LibDetAlt.beq_ne hr]; rfl
  have h1 := det_row_add K n A B C k hk (fun j => by rw [hB, hCk]) (fun r j hr => hO r j hr) (fun r j hr => hCo r j hr)
  have h2 : det K n C = K.mul c (det K n D) :=
    det_row_smul K n D C k c hk (fun j => by rw [hCk, hDk]) (fun r j hr => by rw [hCo r j hr, hDo r j hr])
  have h3 : det K n D = K.zero := det_eq_rows' K n D i k hik hi hk (fun j => by rw [hDo i j hik, hDk])
  rw [h1, h2, h3]; lib_ring

end LibDetRowOp

#print axioms LibDetRowOp.det_eq_rows'
#print axioms LibDetRowOp.det_row_op
