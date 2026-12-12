/-
  lib/SelHalfMem.lean — T46 shared library (G1984, for agent1 T51 (a)): LibSelHalf on a list closed under the involution,
  e.g. the list of all α with N α = n, instead of a list of every element of the type.

  l with each of its elements exactly once (z ∈ l ⇒ OneHotK l z), σ an involution mapping l into l:
    reindex_mem     Σ_{x∈l} f (σ x) = Σ_{x∈l} f x
    sel_swap_mem    Σ_x [¬P x]·G x = Σ_x [P x]·G (σ x)            (P (σ x) ⇔ ¬ P x on l, as two implications)
    sel_half_mem    F ∘ σ = F on l ⇒ Σ_x F x = Σ_x [P x]·F x + Σ_x [P x]·F x
    sel_cnt_mem     |l| = #{P} + #{P}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelHalf

namespace LibSelHalfMem
open LibSum LibSemi LibLegSum LibSelHalf

variable {R : Type} (K : CSemi R) {A : Type} [DecidableEq A]

/-- **Reindexing on a closed list.** -/
theorem reindex_mem (l : List A) (hone : ∀ z, z ∈ l → OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (hcl : ∀ x, x ∈ l → σ x ∈ l) (f : A → R) :
    sum K (fun x => f (σ x)) l = sum K f l := by
  have e1 : sum K (fun x => f (σ x)) l = sum K (fun x => sum K (fun y => K.mul (indK K (decide (y = σ x))) (f y)) l) l :=
    sum_ext_mem K _ _ l (fun x hx => (pickK K l (σ x) (hone _ (hcl x hx)) f).symm)
  rw [e1, sum_swap]
  apply sum_ext_mem K _ _ l
  intro y hy
  have e2 : ∀ x, K.mul (indK K (decide (y = σ x))) (f y) = K.mul (indK K (decide (x = σ y))) (f y) := by
    intro x
    rw [LibGS.decide_congr (p := y = σ x) (q := x = σ y)
      (fun e => by rw [e, inv]) (fun e => by rw [e, inv])]
  rw [sum_ext K _ _ e2, ← sum_mul K (f y)]
  have := hone (σ y) (hcl y hy)
  unfold OneHotK at this
  rw [this, K.one_mul]

theorem sel_swap_mem (l : List A) (hone : ∀ z, z ∈ l → OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (hcl : ∀ x, x ∈ l → σ x ∈ l) (P : A → Prop) [DecidablePred P]
    (hP1 : ∀ x, x ∈ l → P x → ¬ P (σ x)) (hP2 : ∀ x, x ∈ l → ¬ P x → P (σ x)) (G : A → R) :
    sum K (fun x => K.mul (indK K (decide (¬ P x))) (G x)) l
      = sum K (fun x => K.mul (indK K (decide (P x))) (G (σ x))) l := by
  rw [← reindex_mem K l hone σ inv hcl (fun x => K.mul (indK K (decide (¬ P x))) (G x))]
  apply sum_ext_mem K _ _ l
  intro x hx
  show K.mul (indK K (decide (¬ P (σ x)))) (G (σ x)) = _
  by_cases h : P x
  · rw [decide_eq_true (hP1 x hx h), decide_eq_true h]
  · have h2 : ¬ ¬ P (σ x) := fun hn => hn (hP2 x hx h)
    rw [decide_eq_false h2, decide_eq_false h]

/-- **Half on a closed list.** -/
theorem sel_half_mem (l : List A) (hone : ∀ z, z ∈ l → OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (hcl : ∀ x, x ∈ l → σ x ∈ l) (P : A → Prop) [DecidablePred P]
    (hP1 : ∀ x, x ∈ l → P x → ¬ P (σ x)) (hP2 : ∀ x, x ∈ l → ¬ P x → P (σ x))
    (F : A → R) (hF : ∀ x, x ∈ l → F (σ x) = F x) :
    sum K F l = K.add (sum K (fun x => K.mul (indK K (decide (P x))) (F x)) l)
      (sum K (fun x => K.mul (indK K (decide (P x))) (F x)) l) := by
  rw [sum_ext K F _ (split_ind K P F) l, sum_add K, sel_swap_mem K l hone σ inv hcl P hP1 hP2 F,
    sum_ext_mem K (fun x => K.mul (indK K (decide (P x))) (F (σ x))) (fun x => K.mul (indK K (decide (P x))) (F x)) l
      (fun x hx => by rw [hF x hx])]

theorem sel_cnt_mem (l : List A) (hone : ∀ z, z ∈ l → OneHotK K l z) (σ : A → A) (inv : ∀ x, σ (σ x) = x)
    (hcl : ∀ x, x ∈ l → σ x ∈ l) (P : A → Prop) [DecidablePred P]
    (hP1 : ∀ x, x ∈ l → P x → ¬ P (σ x)) (hP2 : ∀ x, x ∈ l → ¬ P x → P (σ x)) :
    sum K (fun _ => K.one) l = K.add (sum K (fun x => indK K (decide (P x))) l)
      (sum K (fun x => indK K (decide (P x))) l) := by
  have h := sel_half_mem K l hone σ inv hcl P hP1 hP2 (fun _ => K.one) (fun _ _ => rfl)
  have e : ∀ x, K.mul (indK K (decide (P x))) K.one = indK K (decide (P x)) := fun x => by
    rw [K.mul_comm, K.one_mul]
  rw [sum_ext K _ _ e l] at h
  exact h

end LibSelHalfMem

#print axioms LibSelHalfMem.reindex_mem
#print axioms LibSelHalfMem.sel_swap_mem
#print axioms LibSelHalfMem.sel_half_mem
#print axioms LibSelHalfMem.sel_cnt_mem
