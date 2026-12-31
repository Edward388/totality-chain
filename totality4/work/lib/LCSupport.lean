/-
  lib/LCSupport.lean — T46 shared library (G1000–G1001): supports of convolutions, and log-concavity of elementary symmetric polynomials.

  Ordered commutative ring (YMChain.ORing):
    cv_zero_l        f ≡ 0 ⇒ f ⋆ g ≡ 0
    cv_zero_above    f_n = 0 (n ≥ A), g_n = 0 (n ≥ B) ⇒ (f ⋆ g)_k = 0 (k + 1 ≥ A + B)
    cv_ne_zero       f, g ≥ 0, nonzero on [0,M], [0,N] ⇒ (f ⋆ g)_k ≠ 0 for k ≤ M + N
    es x l           coefficients of ∏_{y ∈ l} (1 + y t)
    es_lc            positive y's ⇒ e_k(l) is log-concave in k, nonzero exactly for k ≤ |l|
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCFin
import lib.LCGeom

namespace LibLCSupport
open DetChain LibRing LibNewton YMChain LibLCSpread LibLCHeat LibLCConv LibLCGeom LibLCFin

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cv_zero_l : ∀ (k : Nat) (f g : Nat → R), (∀ n, f n = K.zero) → cv K f g k = K.zero
  | 0, f, g, hf => by show K.mul (f 0) (g 0) = K.zero; rw [hf 0]; lib_ring
  | k + 1, f, g, hf => by
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k) = K.zero
    rw [hf 0, cv_zero_l k (fun i => f (i + 1)) g (fun i => hf (i + 1))]; lib_ring

theorem cv_zero_above (B : Nat) (g : Nat → R) (hg : ∀ n, B ≤ n → g n = K.zero) :
    ∀ (k A : Nat) (f : Nat → R), (∀ n, A ≤ n → f n = K.zero) → A + B ≤ k + 1 → cv K f g k = K.zero
  | k, 0, f, hf, _ => cv_zero_l K k f g (fun n => hf n (Nat.zero_le n))
  | 0, A + 1, f, _, h => by
    show K.mul (f 0) (g 0) = K.zero
    have hB : B ≤ 0 := by
      have h2 : A + B + 1 ≤ 0 + 1 := by rw [show A + B + 1 = A + 1 + B by lib_nat]; exact h
      exact Nat.le_trans (Nat.le_add_left B A) (Nat.le_of_succ_le_succ h2)
    rw [hg 0 hB]; lib_ring
  | k + 1, A + 1, f, hf, h => by
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k) = K.zero
    have h2 : A + B ≤ k + 1 := by
      have h3 : A + B + 1 ≤ k + 1 + 1 := by rw [show A + B + 1 = A + 1 + B by lib_nat]; exact h
      exact Nat.le_of_succ_le_succ h3
    rw [hg (k + 1) (Nat.le_trans (Nat.le_add_left B A) h2),
      cv_zero_above B g hg k A (fun i => f (i + 1)) (fun n hn => hf (n + 1) (Nat.succ_le_succ hn)) h2]
    lib_ring

theorem cv_ne_zero (N : Nat) (g : Nat → R) (hg : ∀ n, O.le K.zero (g n)) (hpg : ∀ n, n ≤ N → g n ≠ K.zero) :
    ∀ (k M : Nat) (f : Nat → R), (∀ n, O.le K.zero (f n)) → (∀ n, n ≤ M → f n ≠ K.zero) → k ≤ M + N → cv K f g k ≠ K.zero
  | 0, M, f, hf, hpf, _ => (mul_pos K O _ _ ⟨hf 0, hpf 0 (Nat.zero_le M)⟩ ⟨hg 0, hpg 0 (Nat.zero_le N)⟩).2
  | k + 1, M, f, hf, hpf, h => by
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k) ≠ K.zero
    cases Nat.lt_or_ge N (k + 1) with
    | inr hN =>
      exact add_ne_zero_of_pos K O _ _ (mul_pos K O _ _ ⟨hf 0, hpf 0 (Nat.zero_le M)⟩ ⟨hg _, hpg _ hN⟩)
        (cv_nonneg K O k _ g (fun i => hf (i + 1)) hg)
    | inl hN =>
      cases M with
      | zero =>
        exact absurd (Nat.lt_of_lt_of_le hN (by rw [Nat.zero_add] at h; exact h)) (Nat.lt_irrefl _)
      | succ M' =>
        have h2 : k ≤ M' + N := by
          have h3 : k + 1 ≤ M' + N + 1 := by rw [show M' + N + 1 = M' + 1 + N by lib_nat]; exact h
          exact Nat.le_of_succ_le_succ h3
        have ih := cv_ne_zero N g hg hpg k M' (fun i => f (i + 1)) (fun i => hf (i + 1)) (fun n hn => hpf (n + 1) (Nat.succ_le_succ hn)) h2
        rw [K.add_comm]
        exact add_ne_zero_of_pos K O _ _ ⟨cv_nonneg K O k _ g (fun i => hf (i + 1)) hg, ih⟩
          (O.mul_nonneg _ _ (hf 0) (hg _))

/-- Coefficients of 1 + y t. -/
def lin (y : R) : Nat → R
  | 0 => K.one
  | 1 => y
  | _ + 2 => K.zero

/-- Coefficients of ∏_{y ∈ l} (1 + y t). -/
def es : List R → Nat → R
  | [] => lin K K.zero
  | y :: l => cv K (lin K y) (es l)

theorem lin_props (h10 : K.one ≠ K.zero) (y : R) (hy0 : O.le K.zero y) (hy : y = K.zero ∨ y ≠ K.zero) (M : Nat)
    (hM : (y ≠ K.zero ∧ M = 1) ∨ (y = K.zero ∧ M = 0)) :
    (∀ n, O.le K.zero (lin K y n)) ∧ (∀ n, n ≤ M → lin K y n ≠ K.zero) ∧ (∀ n, M < n → lin K y n = K.zero) ∧
      ∀ n, O.le (K.mul (lin K y n) (lin K y (n + 2))) (K.mul (lin K y (n + 1)) (lin K y (n + 1))) := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_, fun n => ?_⟩
  · match n with
    | 0 => exact zero_le_one K O
    | 1 => exact hy0
    | _ + 2 => exact O.le_refl _
  · match n, hM with
    | 0, _ => exact h10
    | 1, Or.inl ⟨hy, _⟩ => exact hy
    | 1, Or.inr ⟨_, hM0⟩ => rw [hM0] at hn; exact absurd hn (Nat.not_succ_le_zero 0)
    | n + 2, Or.inl ⟨_, hM1⟩ => rw [hM1] at hn; exact absurd (Nat.le_of_succ_le_succ hn) (Nat.not_succ_le_zero n)
    | n + 2, Or.inr ⟨_, hM0⟩ => rw [hM0] at hn; exact absurd hn (Nat.not_succ_le_zero (n + 1))
  · match n, hM with
    | 0, _ => exact absurd hn (Nat.not_lt_zero M)
    | 1, Or.inl ⟨_, hM1⟩ => rw [hM1] at hn; exact absurd hn (Nat.lt_irrefl 1)
    | 1, Or.inr ⟨hy0', _⟩ => exact hy0'
    | _ + 2, _ => rfl
  · match n with
    | 0 => show O.le (K.mul K.one K.zero) (K.mul y y); rw [show K.mul K.one K.zero = K.zero by lib_ring]; exact O.mul_nonneg _ _ hy0 hy0
    | 1 => show O.le (K.mul y K.zero) (K.mul K.zero K.zero); rw [show K.mul y K.zero = K.mul K.zero K.zero by lib_ring]; exact O.le_refl _
    | _ + 2 => exact O.le_refl _

/-- **Elementary symmetric polynomials of positive values are log-concave.** -/
theorem es_lc (h10 : K.one ≠ K.zero) : ∀ l : List R, (∀ y, y ∈ l → Pos K O y) →
    (∀ n, O.le K.zero (es K l n)) ∧ (∀ n, n ≤ l.length → es K l n ≠ K.zero) ∧ (∀ n, l.length < n → es K l n = K.zero) ∧
      ∀ n, O.le (K.mul (es K l n) (es K l (n + 2))) (K.mul (es K l (n + 1)) (es K l (n + 1)))
  | [], _ => lin_props K O h10 K.zero (O.le_refl _) (Or.inl rfl) 0 (Or.inr ⟨rfl, rfl⟩)
  | y :: l, h => by
    have ih := es_lc h10 l (fun z hz => h z (List.Mem.tail y hz))
    have hy := h y (List.Mem.head l)
    have L := lin_props K O h10 y hy.1 (Or.inr hy.2) 1 (Or.inl ⟨hy.2, rfl⟩)
    have elen : (y :: l).length = 1 + l.length := by
      show l.length + 1 = 1 + l.length; exact Nat.add_comm _ _
    refine ⟨fun n => cv_nonneg K O n _ _ L.1 ih.1, fun n hn => ?_, fun n hn => ?_, fun n => ?_⟩
    · rw [elen] at hn
      exact cv_ne_zero K O l.length (es K l) ih.1 ih.2.1 n 1 (lin K y) L.1 L.2.1 hn
    · rw [elen] at hn
      exact cv_zero_above K (l.length + 1) (es K l) (fun m hm => ih.2.2.1 m hm) n 2 (lin K y) (fun m hm => L.2.2.1 m hm)
        (by rw [show 2 + (l.length + 1) = 1 + l.length + 1 + 1 by lib_nat]; exact Nat.succ_le_succ hn)
    · exact conv_logconcave_fin K O (es K l) (lin K y) l.length 1 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2 L.1 L.2.1 L.2.2.1 L.2.2.2 n

end LibLCSupport

#print axioms LibLCSupport.cv_zero_above
#print axioms LibLCSupport.cv_ne_zero
#print axioms LibLCSupport.es_lc

#print axioms LibLCSupport.cv_zero_l
#print axioms LibLCSupport.lin_props
