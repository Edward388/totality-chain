/-
  ym/Signed — T45, cycle 46 (Lad2, any finite gauge group): exact regrouping of signed sums, two-sided bounds.

    bij_sum        if every mask S is c S ∪ d S, then for any Φ (signed):
                     Σ_S Φ(S) = Σ_A Σ_D [A = c(A ∪ D) ∧ D = d(A ∪ D)] Φ(A ∪ D)
    two-sided bounds (no absolute value needed):
    bnd_sum        −b_i ≤ x_i ≤ b_i  ⇒  −Σ b ≤ Σ x ≤ Σ b
    bnd_mul        −α ≤ a ≤ α, −β ≤ b ≤ β, α, β ≥ 0  ⇒  −αβ ≤ ab ≤ αβ
  For a non-abelian group the polymer weights have no sign; these replace the positivity used for ℤ₂.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PosRatio

namespace Signed

open YMChain LinkIntegral MaskSum Closure

variable {R : Type} (K : DetChain.CRing R)

/-- **Exact regrouping of a mask sum along a decomposition S = c S ∪ d S.** -/
theorem bij_sum (n : Nat) (c d : List Bool → List Bool) (Φ : List Bool → R)
    (hc : ∀ S, S.length = n → (c S).length = n) (hd : ∀ S, S.length = n → (d S).length = n)
    (hu : ∀ S, S.length = n → S = orB (c S) (d S)) :
    sumK K Φ (bools n) = sumK K (fun A => sumK K (fun D =>
      if A = c (orB A D) ∧ D = d (orB A D) then Φ (orB A D) else K.zero) (bools n)) (bools n) := by
  have hmem := ChangeVar2D.mem_bools_len n
  -- each term as a triple selection
  have e1 : ∀ A D, A.length = n → D.length = n →
      (if A = c (orB A D) ∧ D = d (orB A D) then Φ (orB A D) else K.zero)
        = sumK K (fun S => if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero) (bools n) := by
    intro A D hA hD
    have hAD := len_orB n A D hA hD
    by_cases cnd : A = c (orB A D) ∧ D = d (orB A D)
    · rw [ip cnd, ← sel K (Φ (orB A D)) n (orB A D) hAD]
      exact sumK_ext K _ _ (fun S => by
        by_cases e : S = orB A D
        · rw [ip e, ip ⟨e, by rw [e]; exact cnd.1, by rw [e]; exact cnd.2⟩, e]
        · rw [ineg e, ineg (fun h => e h.1)]) _
    · rw [ineg cnd]
      exact ((sumK_ext K _ _ (fun S => ineg (fun h => cnd (by rw [← h.1]; exact ⟨h.2.1, h.2.2⟩))) _).trans
        (sum_zero K _)).symm
  rw [sumK_ext_mem K _ _ (bools n) (fun A hA => sumK_ext_mem K _ _ (bools n) (fun D hD => e1 A D (hmem A hA) (hmem D hD)))]
  rw [sumK_ext K _ _ (fun A => sumK_swap K _ (bools n) (bools n)), sumK_swap]
  refine sumK_ext_mem K _ _ (bools n) (fun S hS => ?_)
  have hS' := hmem S hS
  have e2 : ∀ A D, (if S = orB A D ∧ A = c S ∧ D = d S then Φ S else K.zero)
      = (if A = c S then (if D = d S then Φ S else K.zero) else K.zero) := by
    intro A D
    by_cases h1 : A = c S
    · by_cases h2 : D = d S
      · rw [ip ⟨by rw [h1, h2]; exact hu S hS', h1, h2⟩, ip h1, ip h2]
      · rw [ineg (fun h => h2 h.2.2), ip h1, ineg h2]
    · rw [ineg (fun h => h1 h.2.1), ineg h1]
  rw [sumK_ext K _ _ (fun A => sumK_ext K _ _ (fun D => e2 A D) _)]
  have e3 : ∀ A, sumK K (fun D => if A = c S then (if D = d S then Φ S else K.zero) else K.zero) (bools n)
      = (if A = c S then Φ S else K.zero) := by
    intro A
    by_cases h1 : A = c S
    · rw [ip h1]
      exact (sumK_ext K _ _ (fun D => ip h1) _).trans (sel K (Φ S) n (d S) (hd S hS'))
    · rw [ineg h1]
      exact (sumK_ext K _ _ (fun D => ineg h1) _).trans (sum_zero K _)
  rw [sumK_ext K _ _ e3, sel K (Φ S) n (c S) (hc S hS')]

theorem uniq_neg (x y : R) (h : K.add x y = K.zero) : y = K.neg x := by
  have : K.add (K.neg x) (K.add x y) = K.neg x := by rw [h, DetChain.add_zero']
  rw [← K.add_assoc, K.add_comm (K.neg x) x, K.add_neg, K.zero_add] at this
  exact this

variable (O : ORing K)

theorem neg_le_neg (a b : R) (h : O.le a b) : O.le (K.neg b) (K.neg a) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.neg a) (K.neg b)))
  have e1 : K.add a (K.add (K.neg a) (K.neg b)) = K.neg b := by
    rw [← K.add_assoc, K.add_neg, K.zero_add]
  have e2 : K.add b (K.add (K.neg a) (K.neg b)) = K.neg a := by
    rw [K.add_comm (K.neg a), ← K.add_assoc, K.add_neg, K.zero_add]
  rw [e1, e2] at this
  exact this

theorem neg_add' (a b : R) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [DetChain.add_mid4, K.add_neg, K.add_neg, K.zero_add]
  have u : ∀ x y : R, K.add x y = K.zero → y = K.neg x := uniq_neg K
  exact (u _ _ h).symm

theorem bnd_sum {A : Type} (x b : A → R) : ∀ l : List A, (∀ a, memL a l → O.le (K.neg (b a)) (x a) ∧ O.le (x a) (b a)) →
    O.le (K.neg (sumK K b l)) (sumK K x l) ∧ O.le (sumK K x l) (sumK K b l)
  | [], _ => by
    have e : K.neg K.zero = K.zero := by
      have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    show O.le (K.neg K.zero) K.zero ∧ O.le K.zero K.zero
    rw [e]; exact ⟨O.le_refl _, O.le_refl _⟩
  | a :: l, h => by
    have ih := bnd_sum x b l (fun a' ha => h a' (Or.inr ha))
    have ha := h a (Or.inl rfl)
    show O.le (K.neg (K.add (b a) (sumK K b l))) (K.add (x a) (sumK K x l)) ∧
      O.le (K.add (x a) (sumK K x l)) (K.add (b a) (sumK K b l))
    rw [neg_add' K]
    exact ⟨O.add_le_add _ _ _ _ ha.1 ih.1, O.add_le_add _ _ _ _ ha.2 ih.2⟩

theorem neg_mul' (a b : R) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul (K.neg a) b) = K.zero := by
    rw [← DetChain.right_distrib, K.add_neg, DetChain.zero_mul']
  have u : ∀ x y : R, K.add x y = K.zero → y = K.neg x := uniq_neg K
  exact u _ _ h

theorem neg_neg' (a : R) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg a) a = K.zero := by rw [K.add_comm, K.add_neg]
  have u : ∀ x y : R, K.add x y = K.zero → y = K.neg x := uniq_neg K
  exact (u _ _ h).symm

theorem le_neg_of (a : R) (h : O.le a K.zero) : O.le K.zero (K.neg a) := by
  have := neg_le_neg K O _ _ h
  have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
  rw [e] at this; exact this

/-- **Product of two-sided bounds.** -/
theorem bnd_mul (a b α β : R) (hα : O.le K.zero α) (hβ : O.le K.zero β)
    (ha : O.le (K.neg α) a ∧ O.le a α) (hb : O.le (K.neg β) b ∧ O.le b β) :
    O.le (K.neg (K.mul α β)) (K.mul a b) ∧ O.le (K.mul a b) (K.mul α β) := by
  -- write a = sign · |a| by cases on the sign of a and b
  have key : ∀ x y : R, O.le K.zero x → O.le x α → O.le K.zero y → O.le y β → O.le (K.mul x y) (K.mul α β) :=
    fun x y hx hxa hy hyb => Gap.mul_le_mul4 K O x α y β hx hy hβ hxa hyb
  cases O.le_total K.zero a with
  | inl ha0 =>
    cases O.le_total K.zero b with
    | inl hb0 =>
      have u := key a b ha0 ha.2 hb0 hb.2
      have e0 : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      have hneg0 : O.le (K.neg (K.mul α β)) K.zero := by
        have := neg_le_neg K O _ _ (O.mul_nonneg _ _ hα hβ); rw [e0] at this; exact this
      exact ⟨O.le_trans _ _ _ hneg0 (O.mul_nonneg _ _ ha0 hb0), u⟩
    | inr hb0 =>
      -- b ≤ 0: −b ∈ [0, β]
      have nb0 := le_neg_of K O b hb0
      have nbb : O.le (K.neg b) β := by have := neg_le_neg K O _ _ hb.1; rw [neg_neg'] at this; exact this
      have u := key a (K.neg b) ha0 ha.2 nb0 nbb
      have e : K.mul a (K.neg b) = K.neg (K.mul a b) := by rw [K.mul_comm, neg_mul', K.mul_comm]
      rw [e] at u
      refine ⟨by have := neg_le_neg K O _ _ u; rw [neg_neg'] at this; exact this, ?_⟩
      have : O.le (K.mul a b) K.zero := by
        have := O.mul_nonneg _ _ ha0 nb0
        rw [e] at this
        have := neg_le_neg K O _ _ this
        rw [neg_neg'] at this
        have e0 : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
        rw [e0] at this; exact this
      exact O.le_trans _ _ _ this (O.mul_nonneg _ _ hα hβ)
  | inr ha0 =>
    have na0 := le_neg_of K O a ha0
    have naa : O.le (K.neg a) α := by have := neg_le_neg K O _ _ ha.1; rw [neg_neg'] at this; exact this
    cases O.le_total K.zero b with
    | inl hb0 =>
      have u := key (K.neg a) b na0 naa hb0 hb.2
      rw [neg_mul'] at u
      refine ⟨by have := neg_le_neg K O _ _ u; rw [neg_neg'] at this; exact this, ?_⟩
      have : O.le (K.mul a b) K.zero := by
        have := O.mul_nonneg _ _ na0 hb0
        rw [neg_mul'] at this
        have := neg_le_neg K O _ _ this
        rw [neg_neg'] at this
        have e0 : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
        rw [e0] at this; exact this
      exact O.le_trans _ _ _ this (O.mul_nonneg _ _ hα hβ)
    | inr hb0 =>
      have nb0 := le_neg_of K O b hb0
      have nbb : O.le (K.neg b) β := by have := neg_le_neg K O _ _ hb.1; rw [neg_neg'] at this; exact this
      have u := key (K.neg a) (K.neg b) na0 naa nb0 nbb
      have e : K.mul (K.neg a) (K.neg b) = K.mul a b := by
        rw [neg_mul', K.mul_comm a, neg_mul', neg_neg', K.mul_comm]
      rw [e] at u
      have hp : O.le K.zero (K.mul a b) := by
        have := O.mul_nonneg _ _ na0 nb0; rw [e] at this; exact this
      refine ⟨O.le_trans _ _ _ ?_ hp, u⟩
      have := neg_le_neg K O _ _ (O.mul_nonneg _ _ hα hβ)
      have e0 : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      rw [e0] at this; exact this

end Signed

#print axioms Signed.bij_sum
#print axioms Signed.bnd_sum
#print axioms Signed.bnd_mul
