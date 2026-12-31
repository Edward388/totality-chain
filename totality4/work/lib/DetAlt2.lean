/-
  lib/DetAlt2.lean — T46 shared library, cycle 276: if the first two rows are equal then det = 0.

    antisym_sum    G a a = 0, G b a = −G a b ⇒ Σ_{a<N} Σ_{b<N} G a b = 0      (no division by 2: via upper/lower triangles)
    lInv k b       inverse of colMap k (b < k ⇒ b, otherwise b − 1)
    det_rows01     A 0 = A 1 (all columns) ⇒ det (n+2) A = 0
  (on top of DetAlt.minor2_swap, sum_skip. Next: adjacent rows i, i+1 → any two rows.)
  Lean 4 core only, no axioms.
-/
import lib.DetAlt

namespace LibDetAlt2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetAlt

variable {R : Type} (K : CRing R)

def lo (G : Nat → Nat → R) (a b : Nat) : R := cond (Nat.blt b a) (G a b) K.zero

/-- **Antisymmetric double sum = 0.** -/
theorem antisym_sum (G : Nat → Nat → R) (hd : ∀ a, G a a = K.zero) (ha : ∀ a b, G b a = K.neg (G a b)) (N : Nat) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => G a b) (rng N)) (rng N) = K.zero := by
  have split : ∀ a b, G a b = K.add (lo K G a b) (K.neg (lo K G b a)) := by
    intro a b
    unfold lo
    cases Nat.lt_trichotomy a b with
    | inl h => rw [blt_false (Nat.le_of_lt h), blt_true h, ha a b]; show _ = K.add K.zero (K.neg (K.neg (G a b))); lib_ring
    | inr h => cases h with
      | inl e => rw [e, hd b, blt_false (Nat.le_refl b)]; show K.zero = K.add K.zero (K.neg K.zero); lib_ring
      | inr h => rw [blt_true h, blt_false (Nat.le_of_lt h)]; show _ = K.add (G a b) (K.neg K.zero); lib_ring
  rw [sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => split a b) (rng N))]
  rw [sum_ext (toSemi K) _ _ (fun a => LibDetRow.sum_addK K _ _ (rng N)), LibDetRow.sum_addK K]
  rw [sum_ext (toSemi K) (fun a => sum (toSemi K) (fun b => K.neg (lo K G b a)) (rng N)) _
    (fun a => sum_neg K (fun b => lo K G b a) (rng N)), sum_neg K]
  rw [sum_swap (toSemi K) (fun a b => lo K G b a)]
  show K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => lo K G a b) (rng N)) (rng N))
    (K.neg (sum (toSemi K) (fun a => sum (toSemi K) (fun b => lo K G a b) (rng N)) (rng N))) = K.zero
  lib_ring

def lInv (k b : Nat) : Nat := cond (Nat.blt b k) b (b - 1)

theorem sg_pred (a : Nat) (h : 1 ≤ a) : sg K (a - 1) = K.neg (sg K a) := by
  obtain ⟨m, hm⟩ := LibNatSub.le_ex h
  rw [hm, show 1 + m = m + 1 by lib_nat, LibNatSub.add_sub_r]
  show pw K (K.neg K.one) m = K.neg (K.mul (pw K (K.neg K.one) m) (K.neg K.one)); lib_ring

/-- Term of the double expansion placed at column b (≠ k). -/
def H (A : Nat → Nat → R) (n k b : Nat) : R :=
  K.mul (K.mul (sg K (lInv k b)) (A 1 b)) (det K n (minor (minor A k) (lInv k b)))

theorem inner_eq (A : Nat → Nat → R) (n k : Nat) (hk : k < n + 2) :
    det K (n + 1) (minor A k) = sum (toSemi K) (fun b => skipv K (H K A n k) k b) (rng (n + 2)) := by
  show sum (toSemi K) (fun l => K.mul (K.mul (sg K l) (minor A k 0 l)) (det K n (minor (minor A k) l))) (rng (n + 1)) = _
  rw [← sum_skip K (H K A n k) (n + 1) k (Nat.le_of_lt_succ hk)]
  apply sum_ext (toSemi K); intro l
  have e : lInv k (colMap k l) = l := by
    unfold lInv
    cases Nat.lt_or_ge l k with
    | inl h => rw [colMap_lt h, blt_true h]; rfl
    | inr h => rw [colMap_ge h, blt_false (Nat.le_succ_of_le h)]; show l + 1 - 1 = l; exact LibNatSub.add_sub_r l 1
  unfold H; rw [e]; rfl

/-- **If the first two rows are equal then det = 0.** -/
theorem det_rows01 (n : Nat) (A : Nat → Nat → R) (h01 : ∀ j, A 0 j = A 1 j) : det K (n + 2) A = K.zero := by
  let G : Nat → Nat → R := fun a b => K.mul (K.mul (sg K a) (A 0 a)) (skipv K (H K A n a) a b)
  have hdet : det K (n + 2) A = sum (toSemi K) (fun a => sum (toSemi K) (fun b => G a b) (rng (n + 2))) (rng (n + 2)) := by
    show sum (toSemi K) (fun k => K.mul (K.mul (sg K k) (A 0 k)) (det K (n + 1) (minor A k))) (rng (n + 2)) = _
    apply sum_ext_mem (toSemi K); intro a ha
    rw [inner_eq K A n a (LibBinom.mem_rng ha)]
    exact mul_sum (toSemi K) _ _ _
  rw [hdet]
  apply antisym_sum K G
  · intro a; show K.mul _ (cond (Nat.beq a a) K.zero _) = K.zero; rw [LibMod.beq_self]; show K.mul _ K.zero = K.zero; lib_ring
  · -- antisymmetry: show the case b < a, the rest by symmetry
    have key : ∀ a b, b < a → G b a = K.neg (G a b) := by
      intro a b hba
      have ha1 : 1 ≤ a := Nat.lt_of_le_of_lt (Nat.zero_le b) hba
      show K.mul (K.mul (sg K b) (A 0 b)) (cond (Nat.beq a b) K.zero (H K A n b a))
        = K.neg (K.mul (K.mul (sg K a) (A 0 a)) (cond (Nat.beq b a) K.zero (H K A n a b)))
      rw [beq_ne (Nat.ne_of_gt hba), beq_ne (Nat.ne_of_lt hba)]
      show K.mul (K.mul (sg K b) (A 0 b)) (H K A n b a) = K.neg (K.mul (K.mul (sg K a) (A 0 a)) (H K A n a b))
      unfold H lInv
      rw [blt_false (Nat.le_of_lt hba), blt_true hba]
      show K.mul (K.mul (sg K b) (A 0 b)) (K.mul (K.mul (sg K (a - 1)) (A 1 a)) (det K n (minor (minor A b) (a - 1))))
        = K.neg (K.mul (K.mul (sg K a) (A 0 a)) (K.mul (K.mul (sg K b) (A 1 b)) (det K n (minor (minor A a) b))))
      rw [det_ext K n (minor (minor A a) b) (minor (minor A b) (a - 1)) (fun i c _ _ => minor2_swap A hba i c),
        sg_pred K a ha1, ← h01 a, ← h01 b]
      lib_ring
    intro a b
    cases Nat.lt_or_ge b a with
    | inl h => exact key a b h
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl e =>
        rw [e]; show K.mul _ (cond (Nat.beq b b) K.zero _) = K.neg (K.mul _ (cond (Nat.beq b b) K.zero _))
        rw [LibMod.beq_self]; show K.mul _ K.zero = K.neg (K.mul _ K.zero); lib_ring
      | inr h' => rw [key b a h']; lib_ring

end LibDetAlt2

#print axioms LibDetAlt2.antisym_sum
#print axioms LibDetAlt2.inner_eq
#print axioms LibDetAlt2.det_rows01

#print axioms LibDetAlt2.sg_pred
