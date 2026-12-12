/-
  ym/OneFactor — T45, G44-L1 (nearsq-free route): the one-factor LR step. If r_k/p_k is nondecreasing (p > 0) and
  g is nonincreasing ≥ 0 then over k < N
    (Σ g_k r_k)(Σ p_k) ≤ (Σ g_k p_k)(Σ r_k).
  With r_k = Y_kΨ_{n+1}(k), p_k = Y_kΨ_n(k) (Ψ the CG row sums of a fixed v-monotone factor Z) this is
  X·Z ≼_LR Y·Z for X = Y·g. Lean 4 core only, no axioms.
-/
import ym.CgWindow

namespace OneFactor

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_nn (p : Nat → R) (hp : ∀ j, O.le K.zero (p j)) : ∀ N, O.le K.zero (sumN K p N)
  | 0 => O.le_refl _
  | N + 1 => by
    have := O.add_le_add _ _ _ _ (sum_nn p hp N) (hp N)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

theorem sum_ne (p : Nat → R) (hp : ∀ j, O.le K.zero (p j)) (h0 : p 0 ≠ K.zero) : ∀ N, sumN K p (N + 1) ≠ K.zero
  | N, e => by
    have lo : ∀ M, O.le (p 0) (sumN K p (M + 1)) := by
      intro M; induction M with
      | zero => show O.le (p 0) (K.add K.zero (p 0)); rw [show K.add K.zero (p 0) = p 0 by lib_ring]; exact O.le_refl _
      | succ M ih => exact O.le_trans _ _ _ ih (HeatV.le_add_nn K O _ _ (hp _))
    have := lo N
    rw [e] at this
    exact h0 (O.le_antisymm _ _ this (hp 0))

/-- prefix ratio ≤ later prefix ratio: (Σ_{<a} r)(Σ_{<a+d} p) ≤ (Σ_{<a+d} r)(Σ_{<a} p), a ≥ 1 -/
theorem prefix_chain (F : OField.OF K O) (r p : Nat → R) (hp : ∀ j, O.le K.zero (p j)) (hpne : ∀ j, p j ≠ K.zero)
    (h : ∀ j, O.le (K.mul (r j) (p (j + 1))) (K.mul (r (j + 1)) (p j))) (a : Nat) :
    ∀ d, O.le (K.mul (sumN K r (a + 1)) (sumN K p (a + 1 + d))) (K.mul (sumN K r (a + 1 + d)) (sumN K p (a + 1)))
  | 0 => by rw [Nat.add_zero, K.mul_comm]; exact O.le_refl _
  | d + 1 => by
    have ih := prefix_chain F r p hp hpne h a d
    have hk := Window.head_mono K O F r p hp hpne h (a + 1 + d)
    show O.le (K.mul (sumN K r (a + 1)) (sumN K p (a + 1 + d + 1))) (K.mul (sumN K r (a + 1 + d + 1)) (sumN K p (a + 1)))
    apply GridQ.cancel K O F (sumN K p (a + 1 + d)) _ _ (sum_nn K O p hp _) (sum_ne K O p hp (hpne 0) (a + d) |> fun e => by
      rw [show a + 1 + d = a + d + 1 by lib_nat]; exact e)
    have s1 := O.mul_le_mul_right _ _ _ ih (sum_nn K O p hp (a + 1 + d + 1))
    have s2 := O.mul_le_mul_right _ _ _ hk (sum_nn K O p hp (a + 1))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

/-- **one-factor LR step** -/
theorem one_factor (F : OField.OF K O) (r p g : Nat → R) (hp : ∀ j, O.le K.zero (p j)) (hpne : ∀ j, p j ≠ K.zero)
    (h : ∀ j, O.le (K.mul (r j) (p (j + 1))) (K.mul (r (j + 1)) (p j)))
    (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) (N : Nat) :
    O.le (K.mul (sumN K (fun k => K.mul (r k) (g k)) N) (sumN K p N))
      (K.mul (sumN K (fun k => K.mul (p k) (g k)) N) (sumN K r N)) := by
  have ab := AbelLR.abel K O (fun k => K.add (K.mul (sumN K r N) (p k)) (K.neg (K.mul (sumN K p N) (r k)))) g hg hg0 N (by
    intro m hm
    rw [L1Zero.sum_sub K p r (sumN K r N) (sumN K p N) m]
    cases m with
    | zero => show O.le K.zero (K.add (K.mul _ K.zero) (K.neg (K.mul _ K.zero))); rw [show K.add (K.mul (sumN K r N) K.zero) (K.neg (K.mul (sumN K p N) K.zero)) = K.zero by lib_ring]; exact O.le_refl _
    | succ a =>
      have ⟨d, e⟩ := L1Zero.ex_add (a + 1) N hm
      have c := prefix_chain K O F r p hp hpne h a d
      rw [← e] at c
      apply HeatV.sub_nn K O
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ c (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring)
  have split : sumN K (fun k => K.mul (K.add (K.mul (sumN K r N) (p k)) (K.neg (K.mul (sumN K p N) (r k)))) (g k)) N
      = K.add (K.mul (sumN K r N) (sumN K (fun k => K.mul (p k) (g k)) N)) (K.neg (K.mul (sumN K p N) (sumN K (fun k => K.mul (r k) (g k)) N))) := by
    rw [← L1Zero.sum_sub]; exact sumN_ext K _ _ (fun k => by lib_ring) _
  rw [split] at ab
  have t := O.add_le_add _ _ _ _ ab (O.le_refl (K.mul (sumN K p N) (sumN K (fun k => K.mul (r k) (g k)) N)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- Σ_{i<b} r_i p_J ≤ r_J Σ_{i<b} p_i from pairwise comparisons with J -/
theorem col_le (r p : Nat → R) (J a : Nat) (h : ∀ i, i < a → O.le (K.mul (r i) (p J)) (K.mul (r J) (p i))) :
    ∀ b, b ≤ a → O.le (K.mul (sumN K r b) (p J)) (K.mul (r J) (sumN K p b))
  | 0, _ => by show O.le (K.mul K.zero (p J)) (K.mul (r J) K.zero); rw [K.mul_comm K.zero, DetChain.mul_zero, DetChain.mul_zero]; exact O.le_refl _
  | b + 1, hb => by
    have ih := col_le r p J a h b (Nat.le_of_succ_le hb)
    have := O.add_le_add _ _ _ _ ih (h b hb)
    show O.le (K.mul (K.add (sumN K r b) (r b)) (p J)) (K.mul (r J) (K.add (sumN K p b) (p b)))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- (Σ_{i<a} r)(Σ_{j<T} p_{a+j}) ≤ (Σ_{j<T} r_{a+j})(Σ_{i<a} p) -/
theorem block_le (r p : Nat → R) (a : Nat) :
    ∀ T, (∀ i j, i < a → a ≤ j → j < a + T → O.le (K.mul (r i) (p j)) (K.mul (r j) (p i))) → O.le (K.mul (sumN K r a) (sumN K (fun j => p (a + j)) T)) (K.mul (sumN K (fun j => r (a + j)) T) (sumN K p a))
  | 0, _ => by show O.le (K.mul _ K.zero) (K.mul K.zero _); rw [DetChain.mul_zero, K.mul_comm K.zero, DetChain.mul_zero]; exact O.le_refl _
  | T + 1, h => by
    have ih := block_le r p a T (fun i j hi hj hjT => h i j hi hj (Nat.lt_trans hjT (Nat.lt_succ_self _)))
    have c := col_le K O r p (a + T) a (fun i hi => h i (a + T) hi (Nat.le_add_right _ _) (Nat.lt_succ_self _)) a (Nat.le_refl _)
    have := O.add_le_add _ _ _ _ ih c
    show O.le (K.mul (sumN K r a) (K.add (sumN K (fun j => p (a + j)) T) (p (a + T))))
      (K.mul (K.add (sumN K (fun j => r (a + j)) T) (r (a + T))) (sumN K p a))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

theorem sum_split (f : Nat → R) (a : Nat) : ∀ T, sumN K f (a + T) = K.add (sumN K f a) (sumN K (fun j => f (a + j)) T)
  | 0 => by show sumN K f a = K.add (sumN K f a) K.zero; lib_ring
  | T + 1 => by
    show K.add (sumN K f (a + T)) (f (a + T)) = K.add (sumN K f a) (K.add (sumN K (fun j => f (a + j)) T) (f (a + T)))
    rw [sum_split f a T]; lib_ring

/-- **one-factor LR step from pairwise comparisons** (no division) -/
theorem one_factor_pw (r p g : Nat → R) (N : Nat) (h : ∀ i j, i < j → j < N → O.le (K.mul (r i) (p j)) (K.mul (r j) (p i)))
    (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) :
    O.le (K.mul (sumN K (fun k => K.mul (r k) (g k)) N) (sumN K p N))
      (K.mul (sumN K (fun k => K.mul (p k) (g k)) N) (sumN K r N)) := by
  have ab := AbelLR.abel K O (fun k => K.add (K.mul (sumN K r N) (p k)) (K.neg (K.mul (sumN K p N) (r k)))) g hg hg0 N (by
    intro a ha
    rw [L1Zero.sum_sub K p r (sumN K r N) (sumN K p N) a]
    have ⟨T, e⟩ := L1Zero.ex_add a N ha
    have b := block_le K O r p a T (fun i j hi hj hjT => h i j (Nat.lt_of_lt_of_le hi hj) (by rw [e]; exact hjT))
    rw [e, sum_split K r a T, sum_split K p a T]
    apply HeatV.sub_nn K O
    have := O.add_le_add _ _ _ _ b (O.le_refl (K.mul (sumN K r a) (sumN K p a)))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring)
  have split : sumN K (fun k => K.mul (K.add (K.mul (sumN K r N) (p k)) (K.neg (K.mul (sumN K p N) (r k)))) (g k)) N
      = K.add (K.mul (sumN K r N) (sumN K (fun k => K.mul (p k) (g k)) N)) (K.neg (K.mul (sumN K p N) (sumN K (fun k => K.mul (r k) (g k)) N))) := by
    rw [← L1Zero.sum_sub]; exact sumN_ext K _ _ (fun k => by lib_ring) _
  rw [split] at ab
  have t := O.add_le_add _ _ _ _ ab (O.le_refl (K.mul (sumN K p N) (sumN K (fun k => K.mul (r k) (g k)) N)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

end OneFactor

#print axioms OneFactor.prefix_chain
#print axioms OneFactor.one_factor
#print axioms OneFactor.block_le
#print axioms OneFactor.one_factor_pw
