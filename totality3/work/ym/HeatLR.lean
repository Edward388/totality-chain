/-
  ym/HeatLR — T45, G44 (route 6): heat kernels are LR-ordered in the temperature: for 0 ≤ q ≤ q′ the truncated heat lists
  satisfy K_q ≼_LR K_{q′}, i.e. K_q(n+1)K_{q′}(n) ≤ K_q(n)K_{q′}(n+1) for all n, since (n+1)(n+3) = n(n+2) + (2n+3).
  So a one-sided comparison X ≼ K_q can always be weakened to X ≼ K_{q′} (lr_trans). Lean 4 core only, no axioms.
-/
import ym.DecLR

namespace HeatLR

open YMChain LinkIntegral SU2Char MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pmono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le (K.mul (pwR K a n) a) (K.mul (pwR K b n) b)
    have ih := pmono h1 a b ha hab n
    have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
    have s1 := O.mul_le_mul_right _ _ _ ih ha
    have s2 := O.mul_le_mul_right _ _ _ hab (AreaLower.pw_nn K O b hb h1 n)
    rw [K.mul_comm a, K.mul_comm b] at s2
    exact O.le_trans _ _ _ s1 s2

theorem co_out : ∀ (l : List R) (k : Nat), l.length ≤ k → co K l k = K.zero := by
  intro l; induction l with
  | nil => intro k _; rfl
  | cons x l ih => intro k hk; cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k => exact ih k (Nat.le_of_succ_le_succ hk)

theorem ex (n : Nat) : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat

/-- **heat kernels are LR-ordered in q** -/
theorem heat_LR (h1 : O.le K.zero K.one) (q q' : R) (hq : O.le K.zero q) (hqq : O.le q q') (L n : Nat) :
    DecLR.LRat K O (co K (HeatDec.heat K q 0 L)) (co K (HeatDec.heat K q' 0 L)) n := by
  unfold DecLR.LRat
  cases Nat.lt_or_ge (n + 1) L with
  | inl hl =>
    have hn : n < L := Nat.lt_trans (Nat.lt_succ_self n) hl
    rw [SecondRing.co_heat K q L 0 (n + 1) hl, SecondRing.co_heat K q' L 0 n hn, SecondRing.co_heat K q L 0 n hn,
      SecondRing.co_heat K q' L 0 (n + 1) hl, Nat.zero_add, Nat.zero_add, ex, GKS.pwR_add K q (n * (n + 2)) (2 * n + 3), GKS.pwR_add K q' (n * (n + 2)) (2 * n + 3)]
    have hq' : O.le K.zero q' := O.le_trans _ _ _ hq hqq
    have C : O.le K.zero (K.mul (K.mul (K.mul (cN K (n + 1 + 1)) (cN K (n + 1))) (pwR K q (n * (n + 2)))) (pwR K q' (n * (n + 2)))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _))
        (AreaLower.pw_nn K O q hq h1 _)) (AreaLower.pw_nn K O q' hq' h1 _)
    have s := O.mul_le_mul_right _ _ _ (pmono K O h1 q q' hq hqq (2 * n + 3)) C
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring
  | inr hg =>
    have hlen : ∀ p : R, (HeatDec.heat K p 0 L).length ≤ n + 1 := fun p => by rw [SecondRing.len_heat]; exact hg
    rw [co_out K _ (n + 1) (hlen q), co_out K _ (n + 1) (hlen q'), K.mul_comm K.zero, DetChain.mul_zero, DetChain.mul_zero]
    exact O.le_refl _

/-- **LR order gives pointwise ratio bounds**: if b/a is nondecreasing up to n then a_n b_0 ≤ b_n a_0
  (so with a_0 = b_0: a_n ≤ b_n — the pointwise form of G44a from an LR comparison) -/
theorem lr_point (F : OField.OF K O) (a b : Nat → R) (ha : ∀ m, O.le K.zero (a m)) (hb : ∀ m, O.le K.zero (b m))
    (hbne : ∀ m, b m ≠ K.zero) (h : ∀ m, DecLR.LRat K O a b m) :
    ∀ n, O.le (K.mul (a n) (b 0)) (K.mul (b n) (a 0))
  | 0 => by rw [K.mul_comm]; exact O.le_refl _
  | n + 1 => by
    have ih := lr_point F a b ha hb hbne h n
    have hn := h n
    unfold DecLR.LRat at hn
    apply GridQ.cancel K O F (b n) _ _ (hb n) (hbne n)
    have s1 := O.mul_le_mul_right _ _ _ hn (hb 0)
    have s2 := O.mul_le_mul_right _ _ _ ih (hb (n + 1))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring

end HeatLR

#print axioms HeatLR.pmono
#print axioms HeatLR.co_out
#print axioms HeatLR.ex
#print axioms HeatLR.heat_LR
#print axioms HeatLR.lr_point
