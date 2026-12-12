/-
  ym/DecLR — T45, G46: decimation preserves the likelihood-ratio order. If a_{n+1} b_n ≤ a_n b_{n+1} for all n (b/a
  nondecreasing, all entries ≥ 0) then the same holds after decM (entries ↦ entry⁴·w_n with the same weights).
  Lean 4 core only, no axioms.
-/
import ym.TripleE
import ym.HeatPair
import ym.SecondRing

namespace DecLR

open YMChain LinkIntegral SU2Char MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def w (m : Nat) : R := pwR K (F.inv (cN K (m + 1))) 3

theorem co_decM : ∀ (a : List R) m n, co K (decM K O F m a) n = K.mul (pwR K (co K a n) 4) (w K O F (m + n))
  | [], m, n => by show K.zero = K.mul (pwR K K.zero 4) _; show K.zero = K.mul (K.mul (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.zero) K.zero) _; lib_ring
  | x :: a, m, 0 => rfl
  | x :: a, m, n + 1 => by
    show co K (decM K O F (m + 1) a) n = _
    rw [co_decM a (m + 1) n, show m + 1 + n = m + (n + 1) by lib_nat]; rfl

/-- **LR order is preserved by decimation** -/
theorem dec_LR (h1 : O.le K.zero K.one) (a b : List R) (m : Nat) (ha : ∀ n, O.le K.zero (co K a n)) (hb : ∀ n, O.le K.zero (co K b n))
    (hw : ∀ n, O.le K.zero (w K O F n))
    (h : ∀ n, O.le (K.mul (co K a (n + 1)) (co K b n)) (K.mul (co K a n) (co K b (n + 1)))) :
    ∀ n, O.le (K.mul (co K (decM K O F m a) (n + 1)) (co K (decM K O F m b) n))
      (K.mul (co K (decM K O F m a) n) (co K (decM K O F m b) (n + 1))) := by
  intro n
  rw [co_decM, co_decM, co_decM, co_decM]
  have p := SU2Strong4D.pw_mono K O h1 _ _ (O.mul_nonneg _ _ (ha (n + 1)) (hb n)) (h n) 4
  rw [HeatDec.pw_mul_pw, HeatDec.pw_mul_pw] at p
  have ww := O.mul_nonneg _ _ (hw (m + (n + 1))) (hw (m + n))
  have s := O.mul_le_mul_right _ _ _ p ww
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- **L3: decimation keeps a one-sided LR comparison with the heat kernel, q ↦ q⁴** (a list of length L) -/
theorem dec_LR_heat (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq : O.le K.zero q) (a : List R) (L : Nat)
    (ha : ∀ n, O.le K.zero (co K a n)) (hw : ∀ n, O.le K.zero (w K O F n))
    (h : ∀ n, O.le (K.mul (co K a (n + 1)) (co K (HeatDec.heat K q 0 L) n)) (K.mul (co K a n) (co K (HeatDec.heat K q 0 L) (n + 1)))) :
    ∀ n, O.le (K.mul (co K (decM K O F 0 a) (n + 1)) (co K (HeatDec.heat K (pwR K q 4) 0 L) n))
      (K.mul (co K (decM K O F 0 a) n) (co K (HeatDec.heat K (pwR K q 4) 0 L) (n + 1))) := by
  have hb : ∀ n, O.le K.zero (co K (HeatDec.heat K q 0 L) n) := by
    intro n
    cases Nat.lt_or_ge n L with
    | inl hl =>
      rw [SecondRing.co_heat K q L 0 n hl]
      exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O q hq h1 _)
    | inr hg =>
      have : ∀ (l : List R) (k : Nat), l.length ≤ k → co K l k = K.zero := by
        intro l; induction l with
        | nil => intro k _; rfl
        | cons x l ih => intro k hk; cases k with
          | zero => exact absurd hk (Nat.not_succ_le_zero _)
          | succ k => exact ih k (Nat.le_of_succ_le_succ hk)
      rw [this _ n (by rw [SecondRing.len_heat]; exact hg)]; exact O.le_refl _
  have d := dec_LR K O F h1 a (HeatDec.heat K q 0 L) 0 ha hb hw h
  rw [HeatDec.decM_heat K O F h10 h1 q 0 L] at d
  exact d

/-- LR comparison a ≼ b at one index: a_{n+1} b_n ≤ a_n b_{n+1} -/
def LRat (a b : Nat → R) (n : Nat) : Prop := O.le (K.mul (a (n + 1)) (b n)) (K.mul (a n) (b (n + 1)))

/-- **transitivity** through a positive middle sequence -/
theorem lr_trans (F : OField.OF K O) (a b c : Nat → R) (hb : ∀ n, O.le K.zero (b n)) (hbne : ∀ n, b n ≠ K.zero)
    (ha : ∀ n, O.le K.zero (a n)) (hc : ∀ n, O.le K.zero (c n)) (n : Nat)
    (h1 : LRat K O a b n) (h2 : LRat K O b c n) : LRat K O a c n := by
  unfold LRat at *
  -- multiply h1 by c_{n+1}, h2 by a_n: a_{n+1} b_n c_n ≤ a_n b_{n+1} c_n ≤ ... use b_n b_{n+1} > 0
  apply GridQ.cancel K O F (K.mul (b n) (b (n + 1))) _ _ (O.mul_nonneg _ _ (hb n) (hb (n + 1)))
    (fun e => hbne (n + 1) (O.pos_mul_eq_zero _ _ (hb n) (hbne n) e))
  have s1 := O.mul_le_mul_right _ _ _ h1 (O.mul_nonneg _ _ (hb (n + 1)) (hc n))
  have s2 := O.mul_le_mul_right _ _ _ h2 (O.mul_nonneg _ _ (ha n) (hb (n + 1)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

/-- **u bound**: a ≼ b at 0 with a₀ = b₀ = 1 gives a₁ ≤ b₁ -/
theorem lr_u (a b : Nat → R) (h : LRat K O a b 0) (ha : a 0 = K.one) (hb : b 0 = K.one) : O.le (a 1) (b 1) := by
  unfold LRat at h; rw [ha, hb, K.mul_comm, K.one_mul, K.one_mul] at h; exact h

/-- **LR order is closed under pointwise products** (for L0: the Bessel weight as a product of LR-ordered factors) -/
theorem lr_mul (a b c d : Nat → R) (n : Nat) (hc : O.le K.zero (c (n + 1))) (hd : O.le K.zero (d n))
    (ha : O.le K.zero (a n)) (hb1 : O.le K.zero (b (n + 1)))
    (h1 : LRat K O a b n) (h2 : LRat K O c d n) :
    LRat K O (fun m => K.mul (a m) (c m)) (fun m => K.mul (b m) (d m)) n := by
  unfold LRat at *
  show O.le (K.mul (K.mul (a (n + 1)) (c (n + 1))) (K.mul (b n) (d n))) (K.mul (K.mul (a n) (c n)) (K.mul (b (n + 1)) (d (n + 1))))
  have s1 := O.mul_le_mul_right _ _ _ h1 (O.mul_nonneg _ _ hc hd)
  have s2 := O.mul_le_mul_right _ _ _ h2 (O.mul_nonneg _ _ ha hb1)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

end DecLR

#print axioms DecLR.co_decM
#print axioms DecLR.dec_LR
#print axioms DecLR.dec_LR_heat
#print axioms DecLR.lr_trans
#print axioms DecLR.lr_u
#print axioms DecLR.lr_mul
