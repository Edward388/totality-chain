/-
  lib/DetRowsSmul.lean — T46 shared library: scaling a block of consecutive rows by c multiplies the determinant
  by c^m (for resultant scaling Res(f, c g) = c^m Res(f, g)).
    ble_false_of, blt_succ_ne, blt_self, blt_succ_self, ble_add     Bool facts on Nat.ble / Nat.blt
    scl c a m A          rows a ≤ i < a + m multiplied by c
    det_scl              a + m ≤ N ⇒ det (scl c a m A) = c^m det A
    det_rows_smul        the same for any B that agrees with A off the block and with c A on it
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetRow

namespace LibDetRowsSmul
open DetChain LibRing LibDet

variable {R : Type} (K : CRing R)

theorem ble_false_of {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases e : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) h

theorem blt_succ_ne {i k : Nat} (h : i ≠ k) : Nat.blt i (k + 1) = Nat.blt i k := by
  show Nat.ble (i + 1) (k + 1) = Nat.ble (i + 1) k
  show Nat.ble i k = Nat.ble (i + 1) k
  cases e : Nat.ble i k with
  | true =>
    have hik : i ≤ k := Nat.le_of_ble_eq_true e
    have hlt : i < k := match Nat.lt_or_ge i k with
      | Or.inl h' => h'
      | Or.inr h' => absurd (Nat.le_antisymm hik h') h
    exact (Nat.ble_eq_true_of_le hlt).symm
  | false =>
    have hn : ¬ i ≤ k := fun h' => by rw [Nat.ble_eq_true_of_le h'] at e; exact Bool.noConfusion e
    exact (ble_false_of (fun h' => hn (Nat.le_of_succ_le h'))).symm

theorem blt_self (k : Nat) : Nat.blt k k = false := ble_false_of (Nat.not_succ_le_self k)

theorem blt_succ_self (k : Nat) : Nat.blt k (k + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl (k + 1))

theorem ble_add (a m : Nat) : Nat.ble a (a + m) = true := Nat.ble_eq_true_of_le (Nat.le_add_right a m)

def scl (c : R) (a m : Nat) (A : Nat → Nat → R) (i j : Nat) : R :=
  cond (Nat.ble a i && Nat.blt i (a + m)) (K.mul c (A i j)) (A i j)

/-- **Scaling rows a, …, a + m − 1 by c multiplies det by c^m.** -/
theorem det_scl (N : Nat) (c : R) (a : Nat) (A : Nat → Nat → R) : ∀ m, a + m ≤ N →
    det K N (scl K c a m A) = K.mul (pw K c m) (det K N A)
  | 0, _ => by
    have e : det K N (scl K c a 0 A) = det K N A := det_ext K N _ _ (fun i j _ _ => by
      show cond (Nat.ble a i && Nat.blt i (a + 0)) _ _ = _
      cases h : Nat.ble a i with
      | false => rfl
      | true =>
        have hai : a ≤ i := Nat.le_of_ble_eq_true h
        have : Nat.blt i (a + 0) = false := ble_false_of (fun h' => Nat.not_succ_le_self i (Nat.le_trans h' hai))
        rw [this]; rfl)
    rw [e]; show _ = K.mul K.one _; lib_ring
  | m + 1, hm => by
    have ih := det_scl N c a A m (Nat.le_trans (Nat.le_succ _) hm)
    have step : det K N (scl K c a (m + 1) A) = K.mul c (det K N (scl K c a m A)) :=
      LibDetRow.det_row_smul K N (scl K c a m A) (scl K c a (m + 1) A) (a + m) c
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm)
        (fun j => by
          show cond (Nat.ble a (a + m) && Nat.blt (a + m) (a + (m + 1))) _ _
            = K.mul c (cond (Nat.ble a (a + m) && Nat.blt (a + m) (a + m)) _ _)
          rw [ble_add, blt_self, show a + (m + 1) = a + m + 1 from rfl, blt_succ_self]; rfl)
        (fun r j hr => by
          show cond (Nat.ble a r && Nat.blt r (a + (m + 1))) _ _ = cond (Nat.ble a r && Nat.blt r (a + m)) _ _
          rw [show a + (m + 1) = a + m + 1 from rfl, blt_succ_ne hr])
    rw [step, ih]; show _ = K.mul (K.mul (pw K c m) c) _; lib_ring

/-- **Any B equal to A off the block and to c A on it.** -/
theorem det_rows_smul (N : Nat) (c : R) (a m : Nat) (hm : a + m ≤ N) (A B : Nat → Nat → R)
    (hin : ∀ i j, a ≤ i → i < a + m → B i j = K.mul c (A i j))
    (hout : ∀ i j, i < N → (i < a ∨ a + m ≤ i) → B i j = A i j) :
    det K N B = K.mul (pw K c m) (det K N A) := by
  rw [← det_scl K N c a A m hm]
  refine det_ext K N _ _ (fun i j hi _ => ?_)
  show B i j = cond (Nat.ble a i && Nat.blt i (a + m)) _ _
  cases h1 : Nat.ble a i with
  | false => exact hout i j hi (Or.inl (match Nat.lt_or_ge i a with
      | Or.inl h => h
      | Or.inr h => absurd (Nat.ble_eq_true_of_le h) (by rw [h1]; exact Bool.noConfusion)))
  | true =>
    cases h2 : Nat.blt i (a + m) with
    | true => exact hin i j (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
    | false => exact hout i j hi (Or.inr (match Nat.lt_or_ge i (a + m) with
        | Or.inl h => absurd (Nat.ble_eq_true_of_le h) (by show ¬ Nat.blt i (a + m) = true; rw [h2]; exact Bool.noConfusion)
        | Or.inr h => h))

end LibDetRowsSmul

#print axioms LibDetRowsSmul.ble_false_of
#print axioms LibDetRowsSmul.blt_succ_ne
#print axioms LibDetRowsSmul.blt_self
#print axioms LibDetRowsSmul.blt_succ_self
#print axioms LibDetRowsSmul.ble_add
#print axioms LibDetRowsSmul.det_scl
#print axioms LibDetRowsSmul.det_rows_smul
