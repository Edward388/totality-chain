/-
  lib/RowSubsets.lean — T46 shared library, cycle 698 (G566): row-subset expansion (G466 split 1).

    SB k F      Σ_{f : [0,k) → Bool} F f   (recursion: bit k false/true)
    mixF f A B  row r: the row of B if f r, else the row of A
    det_add_rows  det(A + B) = Σ_{f} det(mixF f A B)   (any n; induction on LibDetRow.det_row_add)
  Lean 4 core only, no axioms.
-/
import lib.DetRow

namespace LibRowSubsets
open DetChain LibRing LibDet

variable {R : Type} (K : CRing R)

def setB (f : Nat → Bool) (k : Nat) : Nat → Bool := fun r => cond (Nat.beq r k) true (f r)

def SB : Nat → ((Nat → Bool) → R) → R
  | 0, F => F (fun _ => false)
  | k + 1, F => SB k (fun f => K.add (F f) (F (setB f k)))

/-- f is false on [k, ∞). -/
def Lo (k : Nat) (f : Nat → Bool) : Prop := ∀ r, k ≤ r → f r = false

theorem SB_congr : ∀ (k : Nat) (F G : (Nat → Bool) → R), (∀ f, Lo k f → F f = G f) → SB K k F = SB K k G
  | 0, F, G, h => h _ (fun _ _ => rfl)
  | k + 1, F, G, h => by
    show SB K k _ = SB K k _
    apply SB_congr k; intro f hf
    have h1 : Lo (k + 1) f := fun r hr => hf r (Nat.le_trans (Nat.le_succ k) hr)
    have h2 : Lo (k + 1) (setB f k) := by
      intro r hr
      show cond (Nat.beq r k) true (f r) = false
      cases hb : Nat.beq r k with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb ▸ hr) (Nat.not_succ_le_self k)
      | false => exact hf r (Nat.le_trans (Nat.le_succ k) hr)
    rw [h f h1, h (setB f k) h2]

theorem SB_add : ∀ (k : Nat) (F G : (Nat → Bool) → R), SB K k (fun f => K.add (F f) (G f)) = K.add (SB K k F) (SB K k G)
  | 0, _, _ => rfl
  | k + 1, F, G => by
    show SB K k _ = K.add (SB K k _) (SB K k _)
    rw [← SB_add k]
    apply SB_congr; intro f _; dsimp only
    generalize F f = a; generalize G f = b; generalize F (setB f k) = c; generalize G (setB f k) = d; lib_ring

def mixF (f : Nat → Bool) (A B : Nat → Nat → R) (r c : Nat) : R := cond (f r) (B r c) (A r c)

def addM (A B : Nat → Nat → R) (r c : Nat) : R := K.add (A r c) (B r c)

/-- Rows < k from X, the rest from C. -/
def rsplit (k : Nat) (X C : Nat → Nat → R) (r c : Nat) : R := cond (Nat.blt r k) (X r c) (C r c)

theorem ble_true : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => ble_true a b (Nat.le_of_succ_le_succ h)
theorem ble_false : ∀ a b : Nat, b < a → Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ble_false a b (Nat.lt_of_succ_lt_succ h)
theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n
theorem blt_true {r k : Nat} (h : r < k) : Nat.blt r k = true := ble_true (r + 1) k h
theorem blt_false {r k : Nat} (h : k ≤ r) : Nat.blt r k = false := ble_false (r + 1) k (Nat.lt_succ_of_le h)

theorem main (n : Nat) (A B : Nat → Nat → R) : ∀ k, k ≤ n → ∀ C : Nat → Nat → R,
    det K n (rsplit k (addM K A B) C) = SB K k (fun f => det K n (rsplit k (mixF f A B) C))
  | 0, _, C => by
    show det K n (rsplit 0 (addM K A B) C) = det K n (rsplit 0 (mixF (fun _ => false) A B) C)
    apply det_ext; intro i j _ _; show cond (Nat.blt i 0) _ _ = cond (Nat.blt i 0) _ _; rw [blt_false (Nat.zero_le i)]; rfl; (try rfl)
  | k + 1, hk, C => by
    let CA : Nat → Nat → R := fun r c => cond (Nat.beq r k) (A r c) (C r c)
    let CB : Nat → Nat → R := fun r c => cond (Nat.beq r k) (B r c) (C r c)
    have hk' : k < n := hk
    have split : det K n (rsplit (k + 1) (addM K A B) C)
        = K.add (det K n (rsplit k (addM K A B) CA)) (det K n (rsplit k (addM K A B) CB)) := by
      apply LibDetRow.det_row_add K n _ _ _ k hk'
      · intro j
        show cond (Nat.blt k (k + 1)) _ _ = K.add (cond (Nat.blt k k) _ (cond (Nat.beq k k) _ _)) (cond (Nat.blt k k) _ (cond (Nat.beq k k) _ _))
        rw [blt_true (Nat.lt_succ_self k), blt_false (Nat.le_refl k), beq_self _]; rfl
      · intro r j hr
        show cond (Nat.blt r (k + 1)) _ _ = cond (Nat.blt r k) _ (cond (Nat.beq r k) _ _)
        have hb : Nat.beq r k = false := by
          cases h : Nat.beq r k with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hr
        rw [hb]; (try rfl)
        cases Nat.lt_or_ge r k with
        | inl h => rw [blt_true h, blt_true (Nat.lt_succ_of_lt h)]; (try rfl)
        | inr h =>
          rw [blt_false h, blt_false (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h (fun e => hr e.symm)))]; (try rfl)
      · intro r j hr
        show cond (Nat.blt r k) _ (cond (Nat.beq r k) _ _) = cond (Nat.blt r k) _ (cond (Nat.beq r k) _ _)
        have hb : Nat.beq r k = false := by
          cases h : Nat.beq r k with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hr
        rw [hb]; (try rfl)
    rw [split, main n A B k (Nat.le_of_succ_le hk) CA, main n A B k (Nat.le_of_succ_le hk) CB, ← SB_add]
    show SB K k _ = SB K k _
    apply SB_congr; intro f hf
    have hfk : f k = false := hf k (Nat.le_refl k)
    congr 1
    · apply det_ext; intro i j _ _
      show cond (Nat.blt i k) (mixF f A B i j) (cond (Nat.beq i k) (A i j) (C i j)) = cond (Nat.blt i (k + 1)) (mixF f A B i j) (C i j)
      cases Nat.lt_or_ge i k with
      | inl h => rw [blt_true h, blt_true (Nat.lt_succ_of_lt h)]; (try rfl)
      | inr h =>
        rw [blt_false h]; (try rfl)
        cases Nat.decEq i k with
        | isTrue e => subst e; rw [beq_self _, blt_true (Nat.lt_succ_self i)]; show A i j = cond (f i) _ _; rw [hfk]; rfl
        | isFalse e =>
          have hb : Nat.beq i k = false := by
            cases h' : Nat.beq i k with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h') e
          rw [hb, blt_false (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h (fun e' => e e'.symm)))]; (try rfl)
    · apply det_ext; intro i j _ _
      show cond (Nat.blt i k) (mixF f A B i j) (cond (Nat.beq i k) (B i j) (C i j)) = cond (Nat.blt i (k + 1)) (mixF (setB f k) A B i j) (C i j)
      cases Nat.lt_or_ge i k with
      | inl h =>
        rw [blt_true h, blt_true (Nat.lt_succ_of_lt h)]; (try rfl)
        have hb : Nat.beq i k = false := by
          cases h' : Nat.beq i k with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h') (Nat.ne_of_lt h)
        show cond (f i) _ _ = cond (cond (Nat.beq i k) true (f i)) _ _; rw [hb]; rfl
      | inr h =>
        rw [blt_false h]; (try rfl)
        cases Nat.decEq i k with
        | isTrue e => subst e; rw [beq_self _, blt_true (Nat.lt_succ_self i)]; show B i j = cond (cond (Nat.beq i i) true (f i)) _ _; rw [beq_self _]; rfl
        | isFalse e =>
          have hb : Nat.beq i k = false := by
            cases h' : Nat.beq i k with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h') e
          rw [hb, blt_false (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h (fun e' => e e'.symm)))]; (try rfl)

/-- **Row-subset expansion:** det(A + B) = Σ_f det(mixF f A B). -/
theorem det_add_rows (n : Nat) (A B : Nat → Nat → R) :
    det K n (addM K A B) = SB K n (fun f => det K n (mixF f A B)) := by
  have e := main K n A B n (Nat.le_refl n) (fun _ _ => K.zero)
  have e1 : det K n (rsplit n (addM K A B) (fun _ _ => K.zero)) = det K n (addM K A B) := by
    apply det_ext; intro i j hi _; show cond (Nat.blt i n) _ _ = _; rw [blt_true hi]; rfl
  rw [e1] at e; rw [e]
  apply SB_congr; intro f _
  apply det_ext; intro i j hi _; show cond (Nat.blt i n) _ _ = _; rw [blt_true hi]; rfl

end LibRowSubsets

#print axioms LibRowSubsets.SB_add
#print axioms LibRowSubsets.det_add_rows

#print axioms LibRowSubsets.SB_congr
#print axioms LibRowSubsets.ble_true
#print axioms LibRowSubsets.ble_false
#print axioms LibRowSubsets.beq_self
#print axioms LibRowSubsets.blt_true
#print axioms LibRowSubsets.blt_false
#print axioms LibRowSubsets.main
