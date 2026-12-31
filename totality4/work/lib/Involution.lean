/-
  lib/Involution.lean — T46 shared library, cycle 36: parity of fixed points of an involution on a finite set (for the one-sentence proof of Zagier).

  LANGLANDS_LOG: "Zagier's involution — needs fixed-point parity of an involution on a finite set".
  If l contains each element of A exactly once (OneHotK natS), σ∘σ = id, and A has a decidable strict order lt (asymmetric, distinct elements comparable):
    split_ne           [σx ≠ x] = [x < σx] + [σx < x]
    pair_count         Σ_x [x < σx] = Σ_x [σx < x]          (reindex by σ)
    parity             |l| = |Fix σ| + 2 · #{x : x < σx}
    fixed_exists       |l| odd (|l| = 2q + 1) ⇒ there is a fixed point
  (Natural-number sums; reindexing is lib/LegSum.reindex_bij.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum
import lib.NonRes

namespace LibInv
open LibSum LibSemi LibLegSum

variable {A : Type} [DecidableEq A] (lt : A → A → Prop) [DecidableRel lt]

abbrev NS := natS

def cntN (P : A → Prop) [DecidablePred P] (l : List A) : Nat := sum NS (fun x => indK NS (decide (P x))) l

variable (asym : ∀ x y, lt x y → ¬ lt y x) (tot : ∀ x y, x ≠ y → lt x y ∨ lt y x)
variable (σ : A → A) (inv : ∀ x, σ (σ x) = x)

include asym tot in
theorem split_ne (x : A) :
    indK NS (decide (σ x ≠ x)) = indK NS (decide (lt x (σ x))) + indK NS (decide (lt (σ x) x)) := by
  by_cases h : σ x = x
  · have a : ¬ lt x (σ x) := fun hl => by rw [h] at hl; exact asym x x hl hl
    have b : ¬ lt (σ x) x := fun hl => by rw [h] at hl; exact asym x x hl hl
    rw [decide_eq_false (fun hn => hn h), decide_eq_false a, decide_eq_false b]; rfl
  · rw [decide_eq_true h]
    cases tot (σ x) x h with
    | inl hl =>
      rw [decide_eq_false (asym _ _ hl), decide_eq_true hl]; rfl
    | inr hl =>
      rw [decide_eq_true hl, decide_eq_false (asym _ _ hl)]; rfl

include inv in
theorem pair_count (l : List A) (hall : ∀ z, OneHotK NS l z) :
    cntN (fun x => lt x (σ x)) l = cntN (fun x => lt (σ x) x) l := by
  unfold cntN
  have := reindex_bij NS l hall σ σ inv inv (fun x => indK NS (decide (lt x (σ x))))
  rw [← this]
  apply sum_ext NS
  intro x
  rw [inv]

omit [DecidableEq A] [DecidableRel lt] in
theorem one_eq (P : Prop) [Decidable P] : 1 = indK NS (decide P) + indK NS (decide ¬ P) := by
  by_cases h : P
  · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]; rfl
  · rw [decide_eq_false h, decide_eq_true h]; rfl

include asym tot inv in
/-- **Parity.** |l| = |Fix σ| + 2 · #{x < σx}. -/
theorem parity (l : List A) (hall : ∀ z, OneHotK NS l z) :
    l.length = cntN (fun x => σ x = x) l + 2 * cntN (fun x => lt x (σ x)) l := by
  have h1 : l.length = sum NS (fun x => indK NS (decide (σ x = x)) + indK NS (decide (σ x ≠ x))) l := by
    have : ∀ x, indK NS (decide (σ x = x)) + indK NS (decide (σ x ≠ x)) = 1 := fun x => (one_eq (σ x = x)).symm
    rw [sum_ext NS _ _ this]
    generalize l = l'
    induction l' with
    | nil => rfl
    | cons a l' ih => show l'.length + 1 = 1 + sum NS (fun _ => 1) l'; rw [← ih]; lib_nat
  rw [h1]
  show _ = sum NS (fun x => indK NS (decide (σ x = x))) l + 2 * sum NS (fun x => indK NS (decide (lt x (σ x)))) l
  rw [show sum NS (fun x => indK NS (decide (σ x = x)) + indK NS (decide (σ x ≠ x))) l
      = sum NS (fun x => indK NS (decide (σ x = x))) l + sum NS (fun x => indK NS (decide (σ x ≠ x))) l
      from sum_add NS _ _ l]
  rw [sum_ext NS _ _ (split_ne lt asym tot σ),
    show sum NS (fun x => indK NS (decide (lt x (σ x))) + indK NS (decide (lt (σ x) x))) l
      = sum NS (fun x => indK NS (decide (lt x (σ x)))) l + sum NS (fun x => indK NS (decide (lt (σ x) x))) l
      from sum_add NS _ _ l]
  have pc : sum NS (fun x => indK NS (decide (lt x (σ x)))) l = sum NS (fun x => indK NS (decide (lt (σ x) x))) l :=
    pair_count lt σ inv l hall
  rw [← pc]
  show sum NS (fun x => indK NS (decide (σ x = x))) l
      + (sum NS (fun x => indK NS (decide (lt x (σ x)))) l + sum NS (fun x => indK NS (decide (lt x (σ x)))) l)
    = sum NS (fun x => indK NS (decide (σ x = x))) l + 2 * sum NS (fun x => indK NS (decide (lt x (σ x)))) l
  lib_nat

include asym tot inv in
/-- **Existence of a fixed point.** If |l| = 2q + 1, σ has a fixed point in l. -/
theorem fixed_exists (l : List A) (hall : ∀ z, OneHotK NS l z) (q : Nat) (hodd : l.length = 2 * q + 1) :
    ∃ x, x ∈ l ∧ σ x = x := by
  cases LibNonRes.some_or_all (fun x => ¬ σ x = x) l with
  | inr h =>
    obtain ⟨x, hx, hn⟩ := h
    exact ⟨x, hx, by
      by_cases e : σ x = x
      · exact e
      · exact absurd e hn⟩
  | inl hall' =>
    exfalso
    have hz : cntN (fun x => σ x = x) l = 0 := by
      unfold cntN
      rw [sum_ext_mem NS _ (fun _ => 0) l (fun x hx => by rw [decide_eq_false (hall' x hx)]; rfl)]
      exact sum_zero NS l
    have hp := parity lt asym tot σ inv l hall
    rw [hz, hodd] at hp
    -- 2q + 1 = 0 + 2c has the wrong parity
    have : ∀ q c : Nat, 2 * q + 1 ≠ 0 + 2 * c := by
      intro q c
      induction q generalizing c with
      | zero => cases c with
        | zero => exact fun h => Nat.noConfusion h
        | succ c => intro h; rw [show 0 + 2 * (c + 1) = (2 * c + 1) + 1 by lib_nat] at h; exact Nat.noConfusion (Nat.succ.inj h)
      | succ q ih => cases c with
        | zero => intro h; rw [show 2 * (q + 1) + 1 = (2 * q + 2) + 1 by lib_nat] at h; exact Nat.noConfusion h
        | succ c =>
          intro h
          apply ih c
          rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by lib_nat, show 0 + 2 * (c + 1) = (0 + 2 * c) + 2 by lib_nat] at h
          exact Nat.succ.inj (Nat.succ.inj h)
    exact this q _ hp

end LibInv

#print axioms LibInv.split_ne
#print axioms LibInv.pair_count
#print axioms LibInv.parity
#print axioms LibInv.fixed_exists

#print axioms LibInv.one_eq
