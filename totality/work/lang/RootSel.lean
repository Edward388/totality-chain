/-
  lang/RootSel — the counting step that selects the roots of a factor (LGL P2d-0, T4, K7c, MG9d-3c-3c, toward the
  roots of the layer polynomial in Tower.galois). For approximate roots l of H = G b (|l| = deg G + deg b) let p
  test "G(s) is small" and q test "b(s) is small" (lang/DivTestK.dvK). Every s passes p or q (lang/RootDich), at
  most deg G pass p and at most deg b pass q (lang/HSplitE.few_roots_int), so exactly deg G pass p:
      p ∨ q on l, |filt p l| ≤ a, |filt q l| ≤ b, a + b = |l|  ⇒  |filt p l| = a                 (count_eq)
  For a decreasing family of tests p K (precision K) with constant count the tests agree:
      p (K+1) ⇒ p K on l, |filt (p K) l| = a for all K  ⇒  p K x = p 0 x on l                    (count_const)
  and both steps together (count_family): the selected roots do not depend on the precision.
    bool_eq_imp, not_true_f, count_eq, count_stable, count_const, count_family
  Lean 4 core plus lang/FiltCount; proofs by hand, no axioms.
-/
import lang.FiltCount

namespace RootSel

open FiltCount

theorem bool_eq_imp : ∀ (a b : Bool), (a = true → b = true) → (b = true → a = true) → a = b
  | true, true, _, _ => rfl
  | true, false, h, _ => (h rfl).symm
  | false, true, _, h => h rfl
  | false, false, _, _ => rfl

theorem not_true_f : ∀ (a : Bool), (!a) = true → a = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

section
variable {A : Type}

/-- **p ∨ q on l with |p| ≤ a, |q| ≤ b and a + b = |l| forces |p| = a.** -/
theorem count_eq (p q : A → Bool) (l : List A) (a b : Nat)
    (hpq : ∀ x, x ∈ l → p x = false → q x = true)
    (hp : (filt p l).length ≤ a) (hq : (filt q l).length ≤ b) (hab : a + b = l.length) :
    (filt p l).length = a := by
  have hnq : (filt (fun x => !p x) l).length ≤ (filt q l).length :=
    filt_mono_len q (fun x => !p x) l (fun x hx h => hpq x hx (not_true_f (p x) h))
  have hs : (filt p l).length + (filt (fun x => !p x) l).length = a + b := by
    rw [filt_split p l]
    exact hab.symm
  exact eq_of_bounds _ _ a b hs hp (Nat.le_trans hnq hq)

/-- a decreasing family of tests with constant count is increasing too. -/
theorem count_stable (p : Nat → A → Bool) (l : List A) (a : Nat)
    (mono : ∀ K x, x ∈ l → p (K + 1) x = true → p K x = true)
    (cnt : ∀ K, (filt (p K) l).length = a) :
    ∀ K x, x ∈ l → p K x = true → p (K + 1) x = true := fun K =>
  filt_eq_of_len (p K) (p (K + 1)) l (mono K) (by rw [cnt (K + 1), cnt K])

/-- **constant count: the tests agree at every precision.** -/
theorem count_const (p : Nat → A → Bool) (l : List A) (a : Nat)
    (mono : ∀ K x, x ∈ l → p (K + 1) x = true → p K x = true)
    (cnt : ∀ K, (filt (p K) l).length = a) :
    ∀ K x, x ∈ l → p K x = p 0 x
  | 0, _, _ => rfl
  | K + 1, x, hx => by
    rw [← count_const p l a mono cnt K x hx]
    exact (bool_eq_imp (p K x) (p (K + 1) x) (count_stable p l a mono cnt K x hx) (mono K x hx)).symm

/-- **the selected roots do not depend on the precision.** -/
theorem count_family (p q : Nat → A → Bool) (l : List A) (a b : Nat)
    (hpq : ∀ K x, x ∈ l → p K x = false → q K x = true)
    (hp : ∀ K, (filt (p K) l).length ≤ a) (hq : ∀ K, (filt (q K) l).length ≤ b) (hab : a + b = l.length)
    (mono : ∀ K x, x ∈ l → p (K + 1) x = true → p K x = true) :
    (∀ K, (filt (p K) l).length = a) ∧ ∀ K x, x ∈ l → p K x = p 0 x :=
  have cnt : ∀ K, (filt (p K) l).length = a := fun K => count_eq (p K) (q K) l a b (hpq K) (hp K) (hq K) hab
  ⟨cnt, count_const p l a mono cnt⟩

end

end RootSel

#print axioms RootSel.bool_eq_imp
#print axioms RootSel.not_true_f
#print axioms RootSel.count_eq
#print axioms RootSel.count_stable
#print axioms RootSel.count_const
#print axioms RootSel.count_family
