/-
  lib/CountTransport.lean — T46 shared library (G1990–G1991, for agent1 T51 (a)): moving selected sums along an
  involution or a bijection between two lists (each list holds each of its elements once, LibLegSum.OneHotK).

    swap_count     σ involution mapping l into l, P (σ x) ⇔ Q x on l, F ∘ σ = F on l
                   ⇒ Σ_{x∈l} [P x]·F x = Σ_{x∈l} [Q x]·F x                (e.g. #[α ≡ ω] = #[α ≡ ω²] by conjugation)
    transport      φ : l₂ → {a ∈ l₁ : P a} bijective with inverse ψ
                   ⇒ Σ_{a∈l₁} [P a]·f a = Σ_{b∈l₂} f (φ b)                  (e.g. α = ω̄γ, N γ = n/3)
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelHalfMem

namespace LibCountTransport
open LibSum LibSemi LibLegSum LibSelHalfMem

variable {R : Type} (K : CSemi R)

/-- **Swap.** -/
theorem swap_count {A : Type} [DecidableEq A] (l : List A) (hone : ∀ z, z ∈ l → OneHotK K l z) (σ : A → A)
    (inv : ∀ x, σ (σ x) = x) (hcl : ∀ x, x ∈ l → σ x ∈ l) (P Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, x ∈ l → P (σ x) → Q x) (hQP : ∀ x, x ∈ l → Q x → P (σ x))
    (F : A → R) (hF : ∀ x, x ∈ l → F (σ x) = F x) :
    sum K (fun x => K.mul (indK K (decide (P x))) (F x)) l = sum K (fun x => K.mul (indK K (decide (Q x))) (F x)) l := by
  rw [← reindex_mem K l hone σ inv hcl (fun x => K.mul (indK K (decide (P x))) (F x))]
  apply sum_ext_mem K _ _ l
  intro x hx
  show K.mul (indK K (decide (P (σ x)))) (F (σ x)) = _
  rw [hF x hx]
  by_cases h : Q x
  · rw [decide_eq_true (hQP x hx h), decide_eq_true h]
  · have h2 : ¬ P (σ x) := fun hp => h (hPQ x hx hp)
    rw [decide_eq_false h2, decide_eq_false h]

/-- **Transport along a bijection.** -/
theorem transport {A B : Type} [DecidableEq A] [DecidableEq B] (l1 : List A) (l2 : List B)
    (hone1 : ∀ z, z ∈ l1 → OneHotK K l1 z) (hone2 : ∀ z, z ∈ l2 → OneHotK K l2 z)
    (P : A → Prop) [DecidablePred P] (φ : B → A) (ψ : A → B)
    (hφ : ∀ b, b ∈ l2 → φ b ∈ l1 ∧ P (φ b)) (hψ : ∀ a, a ∈ l1 → P a → ψ a ∈ l2 ∧ φ (ψ a) = a)
    (hψφ : ∀ b, b ∈ l2 → ψ (φ b) = b) (f : A → R) :
    sum K (fun a => K.mul (indK K (decide (P a))) (f a)) l1 = sum K (fun b => f (φ b)) l2 := by
  have e1 : sum K (fun b => f (φ b)) l2 = sum K (fun b => sum K (fun a => K.mul (indK K (decide (a = φ b))) (f a)) l1) l2 :=
    sum_ext_mem K _ _ l2 (fun b hb => (pickK K l1 (φ b) (hone1 _ (hφ b hb).1) f).symm)
  rw [e1, sum_swap]
  apply sum_ext_mem K _ _ l1
  intro a ha
  rw [← sum_mul K (f a)]
  by_cases hP : P a
  · have hs : sum K (fun b => indK K (decide (a = φ b))) l2 = sum K (fun b => indK K (decide (b = ψ a))) l2 := by
      apply sum_ext_mem K _ _ l2
      intro b hb
      by_cases hab : a = φ b
      · have hb' : b = ψ a := by rw [hab, hψφ b hb]
        rw [decide_eq_true hab, decide_eq_true hb']
      · have hb' : ¬ b = ψ a := fun e => hab (by rw [e, (hψ a ha hP).2])
        rw [decide_eq_false hab, decide_eq_false hb']
    have h1 := hone2 (ψ a) (hψ a ha hP).1
    unfold OneHotK at h1
    rw [hs, h1, decide_eq_true hP]
    rfl
  · have hs : sum K (fun b => indK K (decide (a = φ b))) l2 = sum K (fun _ => K.zero) l2 := by
      apply sum_ext_mem K _ _ l2
      intro b hb
      have hab : ¬ a = φ b := fun e => hP (by rw [e]; exact (hφ b hb).2)
      rw [decide_eq_false hab]; rfl
    rw [hs, sum_zero, decide_eq_false hP]
    show K.mul K.zero (f a) = K.mul K.zero (f a)
    rfl

end LibCountTransport

#print axioms LibCountTransport.swap_count
#print axioms LibCountTransport.transport
