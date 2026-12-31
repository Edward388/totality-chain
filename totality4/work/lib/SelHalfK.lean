/-
  lib/SelHalfK.lean — T46 shared library (G1992, for agent1 T51 (a)): LibSelHalfMem and LibCountTransport in the
  YMChain.sumK / FiniteRecChain.delta form used by agent1 (HeckeMult.count_box gives the hypothesis `hone` on box n),
  with selections written `if P x then F x else 0`.

    sum_eq_sumK      LibSum.sum (toSemi K) = YMChain.sumK K
    delta_ind        FiniteRecChain.delta K y z = indK (decide (y = z))
    reindex_K        Σ_{x∈l} f (σ x) = Σ_{x∈l} f x                          (σ involution mapping l into l)
    sel_half_K       P (σ x) ⇔ ¬ P x, F ∘ σ = F on l ⇒ Σ F = Σ_{P} F + Σ_{P} F
    swap_count_K     P (σ x) ⇔ Q x, F ∘ σ = F on l ⇒ Σ_{P} F = Σ_{Q} F
    transport_K      φ : l₂ → {a ∈ l₁ : P a} bijective ⇒ Σ_{a∈l₁, P a} f a = Σ_{b∈l₂} f (φ b)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CountTransport
import FiniteRecChain

namespace LibSelHalfK
open LibSum LibSemi LibLegSum LibSelHalfMem LibCountTransport

variable {R : Type} (K : DetChain.CRing R)

theorem sum_eq_sumK {A : Type} (f : A → R) : ∀ l, sum (toSemi K) f l = YMChain.sumK K f l
  | [] => rfl
  | a :: as => by
    show K.add (f a) (sum (toSemi K) f as) = K.add (f a) (YMChain.sumK K f as)
    rw [sum_eq_sumK f as]

theorem delta_ind {G : Type} [DecidableEq G] (y z : G) :
    FiniteRecChain.delta K y z = indK (toSemi K) (decide (y = z)) := by
  by_cases h : y = z
  · unfold FiniteRecChain.delta; rw [FiniteRecChain.ite_pos' _ _ h, decide_eq_true h]; rfl
  · unfold FiniteRecChain.delta; rw [FiniteRecChain.ite_neg' _ _ h, decide_eq_false h]; rfl

theorem sel_ite {A : Type} (P : A → Prop) [DecidablePred P] (F : A → R) (x : A) :
    (if P x then F x else K.zero) = (toSemi K).mul (indK (toSemi K) (decide (P x))) (F x) := by
  by_cases h : P x
  · rw [FiniteRecChain.ite_pos' _ _ h, decide_eq_true h]; show F x = K.mul K.one (F x); rw [K.one_mul]
  · rw [FiniteRecChain.ite_neg' _ _ h, decide_eq_false h]; show K.zero = K.mul K.zero (F x); rw [DetChain.zero_mul']

theorem onehot_of {A : Type} [DecidableEq A] (l : List A)
    (hone : ∀ z, z ∈ l → YMChain.sumK K (fun y => FiniteRecChain.delta K y z) l = K.one) :
    ∀ z, z ∈ l → OneHotK (toSemi K) l z := by
  intro z hz
  unfold OneHotK
  rw [sum_eq_sumK K]
  show _ = K.one
  rw [← hone z hz]
  exact YMChain.sumK_ext K _ _ (fun y => (delta_ind K y z).symm) l

theorem sel_sum {A : Type} (P : A → Prop) [DecidablePred P] (F : A → R) (l : List A) :
    YMChain.sumK K (fun x => if P x then F x else K.zero) l
      = sum (toSemi K) (fun x => (toSemi K).mul (indK (toSemi K) (decide (P x))) (F x)) l := by
  rw [sum_eq_sumK K]
  exact YMChain.sumK_ext K _ _ (sel_ite K P F) l

theorem reindex_K {A : Type} [DecidableEq A] (l : List A)
    (hone : ∀ z, z ∈ l → YMChain.sumK K (fun y => FiniteRecChain.delta K y z) l = K.one)
    (σ : A → A) (inv : ∀ x, σ (σ x) = x) (hcl : ∀ x, x ∈ l → σ x ∈ l) (f : A → R) :
    YMChain.sumK K (fun x => f (σ x)) l = YMChain.sumK K f l := by
  rw [← sum_eq_sumK K, ← sum_eq_sumK K]
  exact reindex_mem (toSemi K) l (onehot_of K l hone) σ inv hcl f

/-- **Half (agent1 form).** -/
theorem sel_half_K {A : Type} [DecidableEq A] (l : List A)
    (hone : ∀ z, z ∈ l → YMChain.sumK K (fun y => FiniteRecChain.delta K y z) l = K.one)
    (σ : A → A) (inv : ∀ x, σ (σ x) = x) (hcl : ∀ x, x ∈ l → σ x ∈ l) (P : A → Prop) [DecidablePred P]
    (hP1 : ∀ x, x ∈ l → P x → ¬ P (σ x)) (hP2 : ∀ x, x ∈ l → ¬ P x → P (σ x))
    (F : A → R) (hF : ∀ x, x ∈ l → F (σ x) = F x) :
    YMChain.sumK K F l = K.add (YMChain.sumK K (fun x => if P x then F x else K.zero) l)
      (YMChain.sumK K (fun x => if P x then F x else K.zero) l) := by
  rw [sel_sum K P F l, ← sum_eq_sumK K]
  exact sel_half_mem (toSemi K) l (onehot_of K l hone) σ inv hcl P hP1 hP2 F hF

/-- **Swap (agent1 form).** -/
theorem swap_count_K {A : Type} [DecidableEq A] (l : List A)
    (hone : ∀ z, z ∈ l → YMChain.sumK K (fun y => FiniteRecChain.delta K y z) l = K.one)
    (σ : A → A) (inv : ∀ x, σ (σ x) = x) (hcl : ∀ x, x ∈ l → σ x ∈ l) (P Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, x ∈ l → P (σ x) → Q x) (hQP : ∀ x, x ∈ l → Q x → P (σ x))
    (F : A → R) (hF : ∀ x, x ∈ l → F (σ x) = F x) :
    YMChain.sumK K (fun x => if P x then F x else K.zero) l = YMChain.sumK K (fun x => if Q x then F x else K.zero) l := by
  rw [sel_sum K P F l, sel_sum K Q F l]
  exact swap_count (toSemi K) l (onehot_of K l hone) σ inv hcl P Q hPQ hQP F hF

/-- **Transport (agent1 form).** -/
theorem transport_K {A B : Type} [DecidableEq A] [DecidableEq B] (l1 : List A) (l2 : List B)
    (hone1 : ∀ z, z ∈ l1 → YMChain.sumK K (fun y => FiniteRecChain.delta K y z) l1 = K.one)
    (hone2 : ∀ z, z ∈ l2 → YMChain.sumK K (fun y => FiniteRecChain.delta K y z) l2 = K.one)
    (P : A → Prop) [DecidablePred P] (φ : B → A) (ψ : A → B)
    (hφ : ∀ b, b ∈ l2 → φ b ∈ l1 ∧ P (φ b)) (hψ : ∀ a, a ∈ l1 → P a → ψ a ∈ l2 ∧ φ (ψ a) = a)
    (hψφ : ∀ b, b ∈ l2 → ψ (φ b) = b) (f : A → R) :
    YMChain.sumK K (fun a => if P a then f a else K.zero) l1 = YMChain.sumK K (fun b => f (φ b)) l2 := by
  rw [sel_sum K P f l1, ← sum_eq_sumK K]
  exact transport (toSemi K) l1 l2 (onehot_of K l1 hone1) (onehot_of K l2 hone2) P φ ψ hφ hψ hψφ f

end LibSelHalfK

#print axioms LibSelHalfK.sum_eq_sumK
#print axioms LibSelHalfK.delta_ind
#print axioms LibSelHalfK.onehot_of
#print axioms LibSelHalfK.reindex_K
#print axioms LibSelHalfK.sel_half_K
#print axioms LibSelHalfK.swap_count_K
#print axioms LibSelHalfK.transport_K

#print axioms LibSelHalfK.sel_ite
#print axioms LibSelHalfK.sel_sum
