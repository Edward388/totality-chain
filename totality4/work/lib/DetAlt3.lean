/-
  lib/DetAlt3.lean — T46 shared library, cycle 277: adjacent rows.

    det_adj_eq      i + 1 < n, row i = row i+1 ⇒ det n A = 0          (induction on i: rows i−1, i in the minor)
    setR A i u v    matrix with row i replaced by u and row i+1 by v
    det_swap_adj    det (A with rows i, i+1 swapped) = −det A          (multilinear + alternating: expand (u+v, u+v) into four)
    det_eq_rows     i < k < n, row i = row k ⇒ det n A = 0                (cycle 278, adjacent swaps move k to i+1)
  Lean 4 core only, no axioms.
-/
import lib.DetAlt2

namespace LibDetAlt3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetAlt LibDetAlt2 LibDetRow

variable {R : Type} (K : CRing R)

/-- **Two equal adjacent rows give 0.** -/
theorem det_adj_eq : ∀ (n : Nat) (A : Nat → Nat → R) (i : Nat), i + 1 < n → (∀ j, A i j = A (i + 1) j) → det K n A = K.zero
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 1, _, _, h, _ => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | m + 2, A, 0, _, h => det_rows01 K m A h
  | m + 2, A, i + 1, hi, h => by
    show sum (toSemi K) _ (rng (m + 1 + 1)) = K.zero
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j _ => by
      show K.mul (K.mul (sg K j) (A 0 j)) (det K (m + 1) (minor A j)) = K.zero
      rw [det_adj_eq (m + 1) (minor A j) i (Nat.lt_of_succ_lt_succ hi) (fun k => h _)]; lib_ring)]
    exact sum_zero (toSemi K) _

def setR (A : Nat → Nat → R) (i : Nat) (u v : Nat → R) : Nat → Nat → R :=
  fun r j => cond (Nat.beq r i) (u j) (cond (Nat.beq r (i + 1)) (v j) (A r j))

theorem setR_i (A : Nat → Nat → R) (i : Nat) (u v : Nat → R) (j : Nat) : setR A i u v i j = u j := by
  unfold setR; rw [LibMod.beq_self]; rfl

theorem setR_i1 (A : Nat → Nat → R) (i : Nat) (u v : Nat → R) (j : Nat) : setR A i u v (i + 1) j = v j := by
  unfold setR; rw [beq_ne (fun e => Nat.succ_ne_self i e), LibMod.beq_self]; rfl

theorem setR_other (A : Nat → Nat → R) (i : Nat) (u v u' v' : Nat → R) (r j : Nat) (h1 : r ≠ i) (h2 : r ≠ i + 1) :
    setR A i u v r j = setR A i u' v' r j := by
  unfold setR; rw [beq_ne h1, beq_ne h2]; rfl

theorem add_u (A : Nat → Nat → R) (n i : Nat) (hi : i + 1 < n) (u u' v : Nat → R) :
    det K n (setR A i (fun j => K.add (u j) (u' j)) v) = K.add (det K n (setR A i u v)) (det K n (setR A i u' v)) :=
  det_row_add K n (setR A i u v) _ (setR A i u' v) i (Nat.lt_of_succ_lt hi)
    (fun j => by rw [setR_i, setR_i, setR_i])
    (fun r j hr => by
      cases Nat.decEq r (i + 1) with
      | isTrue e => rw [e, setR_i1, setR_i1]
      | isFalse e => exact setR_other A i _ _ _ _ r j hr e)
    (fun r j hr => by
      cases Nat.decEq r (i + 1) with
      | isTrue e => rw [e, setR_i1, setR_i1]
      | isFalse e => exact setR_other A i _ _ _ _ r j hr e)

theorem add_v (A : Nat → Nat → R) (n i : Nat) (hi : i + 1 < n) (u v v' : Nat → R) :
    det K n (setR A i u (fun j => K.add (v j) (v' j))) = K.add (det K n (setR A i u v)) (det K n (setR A i u v')) :=
  det_row_add K n (setR A i u v) _ (setR A i u v') (i + 1) hi
    (fun j => by rw [setR_i1, setR_i1, setR_i1])
    (fun r j hr => by
      cases Nat.decEq r i with
      | isTrue e => rw [e, setR_i, setR_i]
      | isFalse e => exact setR_other A i _ _ _ _ r j e hr)
    (fun r j hr => by
      cases Nat.decEq r i with
      | isTrue e => rw [e, setR_i, setR_i]
      | isFalse e => exact setR_other A i _ _ _ _ r j e hr)

theorem setR_same (A : Nat → Nat → R) (n i : Nat) (hi : i + 1 < n) (u : Nat → R) : det K n (setR A i u u) = K.zero :=
  det_adj_eq K n _ i hi (fun j => by rw [setR_i, setR_i1])

/-- **Swapping adjacent rows = −1.** -/
theorem det_swap_adj (A : Nat → Nat → R) (n i : Nat) (hi : i + 1 < n) :
    det K n (setR A i (A (i + 1)) (A i)) = K.neg (det K n A) := by
  let a := A i
  let b := A (i + 1)
  have h0 : det K n (setR A i (fun j => K.add (a j) (b j)) (fun j => K.add (a j) (b j))) = K.zero := setR_same K A n i hi _
  rw [add_u K A n i hi, add_v K A n i hi, add_v K A n i hi, setR_same K A n i hi a, setR_same K A n i hi b] at h0
  have hA : det K n (setR A i a b) = det K n A := det_ext K n _ _ (fun r j _ _ => by
    cases Nat.decEq r i with
    | isTrue e => rw [e, setR_i]
    | isFalse e =>
      cases Nat.decEq r (i + 1) with
      | isTrue e' => rw [e', setR_i1]
      | isFalse e' => unfold setR; rw [beq_ne e, beq_ne e']; rfl)
  rw [hA] at h0
  have : det K n (setR A i b a) = K.add (K.add (K.add K.zero (det K n A)) (K.add (det K n (setR A i b a)) K.zero)) (K.neg (det K n A)) := by lib_ring
  rw [this, h0]; lib_ring

/-- **Any two equal rows give 0.** Rows i and i + 1 + d. -/
theorem det_eq_rows (n : Nat) : ∀ (d : Nat) (A : Nat → Nat → R) (i : Nat), i + 1 + d < n →
    (∀ j, A i j = A (i + 1 + d) j) → det K n A = K.zero
  | 0, A, i, hi, h => det_adj_eq K n A i hi h
  | d + 1, A, i, hi, h => by
    have hk : (i + 1 + d) + 1 < n := by rw [show i + 1 + d + 1 = i + 1 + (d + 1) by lib_nat]; exact hi
    have hs := det_swap_adj K A n (i + 1 + d) hk
    have ne1 : i ≠ i + 1 + d := fun e => by
      have : i < i + 1 + d := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _)
      rw [← e] at this; exact Nat.lt_irrefl _ this
    have ne2 : i ≠ i + 1 + d + 1 := fun e => by
      have : i < i + 1 + d + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_trans (Nat.le_add_right _ d) (Nat.le_succ _))
      rw [← e] at this; exact Nat.lt_irrefl _ this
    have hz : det K n (setR A (i + 1 + d) (A (i + 1 + d + 1)) (A (i + 1 + d))) = K.zero := by
      apply det_eq_rows n d _ i (Nat.lt_of_succ_lt hk)
      intro j
      rw [setR_i]
      unfold setR; rw [beq_ne ne1, beq_ne ne2]
      show A i j = A (i + 1 + d + 1) j
      rw [h j, show i + 1 + (d + 1) = i + 1 + d + 1 by lib_nat]
    rw [hz] at hs
    have : det K n A = K.neg (K.neg (det K n A)) := by lib_ring
    rw [this, ← hs]; lib_ring

end LibDetAlt3

#print axioms LibDetAlt3.det_adj_eq
#print axioms LibDetAlt3.det_swap_adj
#print axioms LibDetAlt3.det_eq_rows

#print axioms LibDetAlt3.setR_i
#print axioms LibDetAlt3.setR_i1
#print axioms LibDetAlt3.setR_other
#print axioms LibDetAlt3.add_u
#print axioms LibDetAlt3.add_v
#print axioms LibDetAlt3.setR_same
