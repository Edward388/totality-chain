/-
  lib/SelHalf.lean — T46 shared library (G1978, for agent1 T51 (a) selection step "exactly one of ±α has a + b ≡ 1"):
  a predicate that flips under an involution selects half of every invariant sum.

  l contains every element of A exactly once (LibLegSum.OneHotK), σ an involution, P (σ x) ⇔ ¬ P x (as two implications):
    split_ind   F x = [P x]·F x + [¬P x]·F x
    sel_swap    Σ_x [¬P x]·G x = Σ_x [P x]·G (σ x)                       (every G)
    sel_half    F ∘ σ = F  ⇒  Σ_x F x = Σ_x [P x]·F x + Σ_x [P x]·F x      (so Σ_P F = ½ Σ F)
    sel_cnt     #{x : P x} + #{x : P x} = |l|                              (F = 1)
  Any commutative semiring (natural numbers, integers, …); the condition "N α = n" goes into F.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum

namespace LibSelHalf
open LibSum LibSemi LibLegSum

variable {R : Type} (K : CSemi R) {A : Type} [DecidableEq A]

omit [DecidableEq A] in
theorem split_ind (P : A → Prop) [DecidablePred P] (F : A → R) (x : A) :
    F x = K.add (K.mul (indK K (decide (P x))) (F x)) (K.mul (indK K (decide (¬ P x))) (F x)) := by
  by_cases h : P x
  · rw [decide_eq_true h, decide_eq_false (fun hn => hn h)]
    show F x = K.add (K.mul K.one (F x)) (K.mul K.zero (F x))
    rw [K.one_mul, K.zero_mul, K.add_comm, K.zero_add]
  · rw [decide_eq_false h, decide_eq_true h]
    show F x = K.add (K.mul K.zero (F x)) (K.mul K.one (F x))
    rw [K.one_mul, K.zero_mul, K.zero_add]

omit [DecidableEq A] in
theorem ind_flip (P : A → Prop) [DecidablePred P] (σ : A → A) (hP1 : ∀ x, P x → ¬ P (σ x))
    (hP2 : ∀ x, ¬ P x → P (σ x)) (x : A) :
    indK K (decide (¬ P (σ x))) = indK K (decide (P x)) := by
  by_cases h : P x
  · rw [decide_eq_true (hP1 x h), decide_eq_true h]
  · have h2 : ¬ ¬ P (σ x) := fun hn => hn (hP2 x h)
    rw [decide_eq_false h2, decide_eq_false h]

/-- **Swap.** Σ_x [¬P x] G x = Σ_x [P x] G (σ x). -/
theorem sel_swap (l : List A) (hall : ∀ z, OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (P : A → Prop) [DecidablePred P] (hP1 : ∀ x, P x → ¬ P (σ x)) (hP2 : ∀ x, ¬ P x → P (σ x)) (G : A → R) :
    sum K (fun x => K.mul (indK K (decide (¬ P x))) (G x)) l
      = sum K (fun x => K.mul (indK K (decide (P x))) (G (σ x))) l := by
  rw [← reindex_bij K l hall σ σ inv inv (fun x => K.mul (indK K (decide (¬ P x))) (G x))]
  apply sum_ext K
  intro x
  show K.mul (indK K (decide (¬ P (σ x)))) (G (σ x)) = _
  rw [ind_flip K P σ hP1 hP2 x]

/-- **Half.** F ∘ σ = F ⇒ Σ F = 2·Σ_P F. -/
theorem sel_half (l : List A) (hall : ∀ z, OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (P : A → Prop) [DecidablePred P] (hP1 : ∀ x, P x → ¬ P (σ x)) (hP2 : ∀ x, ¬ P x → P (σ x))
    (F : A → R) (hF : ∀ x, F (σ x) = F x) :
    sum K F l = K.add (sum K (fun x => K.mul (indK K (decide (P x))) (F x)) l)
      (sum K (fun x => K.mul (indK K (decide (P x))) (F x)) l) := by
  rw [sum_ext K F _ (split_ind K P F) l, sum_add K, sel_swap K l hall σ inv P hP1 hP2 F,
    sum_ext K (fun x => K.mul (indK K (decide (P x))) (F (σ x))) (fun x => K.mul (indK K (decide (P x))) (F x))
      (fun x => by rw [hF x]) l]

/-- **Count.** #{P} + #{P} = |l|, as sums of indicators. -/
theorem sel_cnt (l : List A) (hall : ∀ z, OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (P : A → Prop) [DecidablePred P] (hP1 : ∀ x, P x → ¬ P (σ x)) (hP2 : ∀ x, ¬ P x → P (σ x)) :
    sum K (fun _ => K.one) l = K.add (sum K (fun x => indK K (decide (P x))) l)
      (sum K (fun x => indK K (decide (P x))) l) := by
  have h := sel_half K l hall σ inv P hP1 hP2 (fun _ => K.one) (fun _ => rfl)
  have e : ∀ x, K.mul (indK K (decide (P x))) K.one = indK K (decide (P x)) := fun x => by
    rw [K.mul_comm, K.one_mul]
  rw [sum_ext K _ _ e l] at h
  exact h

end LibSelHalf

#print axioms LibSelHalf.split_ind
#print axioms LibSelHalf.ind_flip
#print axioms LibSelHalf.sel_swap
#print axioms LibSelHalf.sel_half
#print axioms LibSelHalf.sel_cnt
