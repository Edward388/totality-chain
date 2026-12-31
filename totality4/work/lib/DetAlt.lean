/-
  lib/DetAlt.lean — T46 shared library, cycle 274: preparation for the alternating property of the determinant — order of column deletion.

    colMap k c         original column that column c of the minor refers to (c < k ⇒ c, else c + 1)
    blt_true/false     values of Nat.blt (Nat.ble_eq uses propext, so done directly)
    minor_col          minor A k i c = A (i+1) (colMap k c)
    minor2_swap        l < k ⇒ minor (minor A k) l = minor (minor A l) (k − 1)    (same matrix with the two columns {l, k} deleted, pointwise)
    sum_skip           k ≤ N ⇒ Σ_{l<N} f(colMap k l) = Σ_{b<N+1, b ≠ k} f(b)              (cycle 275)
  (Next: if the first two rows are equal, the (k, l) and (l, k − 1) terms of the double expansion cancel, so det = 0.)
  Lean 4 core only, no axioms.
-/
import lib.DetRow
import lib.NatSub

namespace LibDetAlt
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_lt (Nat.lt_succ_of_le h))

def colMap (k c : Nat) : Nat := cond (Nat.blt c k) c (c + 1)

theorem colMap_lt {k c : Nat} (h : c < k) : colMap k c = c := by unfold colMap; rw [blt_true h]; rfl
theorem colMap_ge {k c : Nat} (h : k ≤ c) : colMap k c = c + 1 := by unfold colMap; rw [blt_false h]; rfl

variable {R : Type}

theorem minor_col (A : Nat → Nat → R) (k i c : Nat) : minor A k i c = A (i + 1) (colMap k c) := rfl

/-- **l < k ⇒ minor (minor A k) l = minor (minor A l) (k − 1)** (pointwise). -/
theorem minor2_swap (A : Nat → Nat → R) {k l : Nat} (hlk : l < k) (i c : Nat) :
    minor (minor A k) l i c = minor (minor A l) (k - 1) i c := by
  rw [minor_col, minor_col, minor_col, minor_col]
  obtain ⟨m, hm⟩ := LibNatSub.le_ex (show l + 1 ≤ k from hlk)
  have hk1 : k - 1 = l + m := by rw [hm, show l + 1 + m = (l + m) + 1 by lib_nat]; exact LibNatSub.add_sub_r _ 1
  rw [hk1]
  cases Nat.lt_or_ge c l with
  | inl h1 =>
    have h2 : c < l + m := Nat.lt_of_lt_of_le h1 (Nat.le_add_right l m)
    have h3 : c < k := Nat.lt_of_lt_of_le h1 (Nat.le_of_lt hlk)
    rw [colMap_lt h1, colMap_lt h3, colMap_lt h2, colMap_lt h1]
  | inr h1 =>
    cases Nat.lt_or_ge c (l + m) with
    | inl h2 =>
      have h3 : c + 1 < k := by rw [hm, show l + 1 + m = (l + m) + 1 by lib_nat]; exact Nat.succ_lt_succ h2
      rw [colMap_ge h1, colMap_lt h3, colMap_lt h2, colMap_ge h1]
    | inr h2 =>
      have h3 : k ≤ c + 1 := by rw [hm, show l + 1 + m = (l + m) + 1 by lib_nat]; exact Nat.succ_le_succ h2
      have h4 : l ≤ c + 1 := Nat.le_succ_of_le h1
      rw [colMap_ge h1, colMap_ge h3, colMap_ge h2, colMap_ge h4]

section Ring
variable (K : CRing R)

/-- Values with b = k removed. -/
def skipv (f : Nat → R) (k b : Nat) : R := cond (Nat.beq b k) K.zero (f b)

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (LibMod.beq_true e) h

theorem sum_colMap_low (f : Nat → R) (k : Nat) : ∀ N, N ≤ k →
    sum (toSemi K) (fun l => f (colMap k l)) (rng N) = sum (toSemi K) f (rng N)
  | 0, _ => rfl
  | N + 1, h => by
    rw [sum_rng_succ, sum_rng_succ, sum_colMap_low f k N (Nat.le_of_succ_le h), colMap_lt h]

theorem sum_skip_low (f : Nat → R) (k : Nat) : ∀ N, N ≤ k →
    sum (toSemi K) (fun b => skipv K f k b) (rng N) = sum (toSemi K) f (rng N)
  | 0, _ => rfl
  | N + 1, h => by
    rw [sum_rng_succ, sum_rng_succ, sum_skip_low f k N (Nat.le_of_succ_le h)]
    unfold skipv; rw [beq_ne (Nat.ne_of_lt h)]; rfl

/-- **Σ_{l<N} f(colMap k l) = Σ_{b<N+1} [b ≠ k] f(b)** (k ≤ N). -/
theorem sum_skip (f : Nat → R) : ∀ (N k : Nat), k ≤ N →
    sum (toSemi K) (fun l => f (colMap k l)) (rng N) = sum (toSemi K) (fun b => skipv K f k b) (rng (N + 1))
  | 0, k, h => by
    have hk : k = 0 := Nat.le_antisymm h (Nat.zero_le _)
    show K.zero = K.add (skipv K f k 0) K.zero
    unfold skipv; rw [hk]; show K.zero = K.add K.zero K.zero; lib_ring
  | N + 1, k, h => by
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      rw [e, sum_colMap_low K f (N + 1) (N + 1) (Nat.le_refl _), sum_rng_succ (toSemi K) _ (N + 1),
        sum_skip_low K f (N + 1) (N + 1) (Nat.le_refl _)]
      unfold skipv; rw [show Nat.beq (N + 1) (N + 1) = true from LibMod.beq_self _]
      show _ = K.add _ K.zero; lib_ring
    | inr hlt =>
      have hkN : k ≤ N := Nat.le_of_lt_succ hlt
      rw [sum_rng_succ, sum_skip f N k hkN, sum_rng_succ (toSemi K) _ (N + 1), colMap_ge hkN]
      unfold skipv; rw [beq_ne (fun e => Nat.lt_irrefl _ (e ▸ hlt))]; rfl
end Ring

end LibDetAlt

#print axioms LibDetAlt.blt_true
#print axioms LibDetAlt.blt_false
#print axioms LibDetAlt.minor2_swap
#print axioms LibDetAlt.sum_skip

#print axioms LibDetAlt.colMap_lt
#print axioms LibDetAlt.colMap_ge
#print axioms LibDetAlt.minor_col
#print axioms LibDetAlt.beq_ne
#print axioms LibDetAlt.sum_colMap_low
#print axioms LibDetAlt.sum_skip_low
