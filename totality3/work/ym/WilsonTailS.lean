/-
  ym/WilsonTailS — T45, G76b2: the sum comparison used to absorb the truncation tail of the Wilson VV polynomial:
  if L₀ + δ ≤ R₀, L_s ≤ R_s for 1 ≤ s < Kk, R ≥ 0 and the tail Σ_{Kk ≤ s < Kk+n} L_s ≤ δ, then
  Σ_{s < Kk+n} L_s ≤ Σ_{s < Kk+n} R_s. Lean 4 core only, no axioms.
-/
import ym.CBLib
import ym.TripleE

namespace WilsonTailS

open YMChain QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumN_nn (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) : ∀ n, O.le K.zero (sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le K.zero (K.add (sumN K f n) (f n))
    have := O.add_le_add _ _ _ _ (sumN_nn f hf n) (hf n)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

/-- the head part: Σ_{s<k+1} L_s + δ ≤ Σ_{s<k+1} R_s -/
theorem head (L Rr : Nat → R) (δ : R) (Kk : Nat) (h0 : O.le (K.add (L 0) δ) (Rr 0))
    (hmid : ∀ s, 1 ≤ s → s < Kk → O.le (L s) (Rr s)) : ∀ k, k + 1 ≤ Kk →
    O.le (K.add (sumN K L (k + 1)) δ) (sumN K Rr (k + 1))
  | 0, _ => by
    show O.le (K.add (K.add K.zero (L 0)) δ) (K.add K.zero (Rr 0))
    rw [K.zero_add, K.zero_add]; exact h0
  | k + 1, hk => by
    have ih := head L Rr δ Kk h0 hmid k (Nat.le_of_succ_le hk)
    have m := hmid (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk
    show O.le (K.add (K.add (sumN K L (k + 1)) (L (k + 1))) δ) (K.add (sumN K Rr (k + 1)) (Rr (k + 1)))
    have := O.add_le_add _ _ _ _ ih m
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) this
    lib_ring

/-- **tail absorption** -/
theorem sum_cmp (L Rr : Nat → R) (δ : R) (Kk n : Nat) (hK : 1 ≤ Kk) (h0 : O.le (K.add (L 0) δ) (Rr 0))
    (hmid : ∀ s, 1 ≤ s → s < Kk → O.le (L s) (Rr s)) (hR : ∀ s, O.le K.zero (Rr s))
    (htail : O.le (sumN K (fun i => L (i + Kk)) n) δ) :
    O.le (sumN K L (n + Kk)) (sumN K Rr (n + Kk)) := by
  rw [CBLib.sumN_peel K L Kk n, CBLib.sumN_peel K Rr Kk n]
  have ⟨k, hk⟩ := Nat.le.dest hK
  have hd := head K O L Rr δ Kk h0 hmid k (by rw [← hk]; exact Nat.le_of_eq (by lib_nat))
  rw [show k + 1 = Kk by rw [← hk]; lib_nat] at hd
  have tR := sumN_nn K O _ (fun i => hR (i + Kk)) n
  have a := O.add_le_add _ _ _ _ (O.le_refl (sumN K L Kk)) htail
  have b := O.add_le_add _ _ _ _ hd tR
  refine O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_)))
  · lib_ring
  · lib_ring

end WilsonTailS

#print axioms WilsonTailS.sumN_nn
#print axioms WilsonTailS.head
#print axioms WilsonTailS.sum_cmp
