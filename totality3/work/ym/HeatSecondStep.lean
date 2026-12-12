/-
  ym/HeatSecondStep — T45, G60 piece (c): two bond-moving products below a heat list.
  (i) an LR comparison against a positive list turns back into a factorization A = B·g with g nonincreasing
      (lr_factor, field inverse);
  (ii) for 0 < P, 2P ≤ 1: if X is v-good of length M+2 with X = K_{P⁴}·g (g nonincreasing), then
      Y = X·X (length 2M+3) satisfies Y·Y ≼_LR K_P at every level (two_products).
  Lean 4 core only, no axioms.
-/
import ym.HeatFirstStep

namespace HeatSecondStep

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the ratio sequence A_k / B_k -/
def gfac (F : OField.OF K O) (A B : List R) (k : Nat) : R := K.mul (co K A k) (F.inv (co K B k))

/-- **LR ⇒ factorization**: A ≼_LR B (B positive on its length L, A of length L) gives A = B·g, g ↓, g ≥ 0 -/
theorem lr_factor (F : OField.OF K O) (A B : List R) (L : Nat) (hA : A.length = L) (hB : B.length = L)
    (hAn : ∀ k, O.le K.zero (co K A k)) (hBn : ∀ k, O.le K.zero (co K B k)) (hBp : ∀ k, k < L → co K B k ≠ K.zero)
    (hlr : ∀ n, n + 1 < L → DecLR.LRat K O (co K A) (co K B) n) :
    (∀ k, co K A k = K.mul (co K B k) (gfac K O F A B k)) ∧ (∀ k, O.le K.zero (gfac K O F A B k)) ∧
    (∀ k, O.le (gfac K O F A B (k + 1)) (gfac K O F A B k)) := by
  have ginn : ∀ k, k < L → O.le K.zero (F.inv (co K B k)) := fun k hk => F.inv_pos _ (hBn k) (hBp k hk)
  have Az : ∀ k, L ≤ k → co K A k = K.zero := fun k hk => HeatLR.co_out K A k (by rw [hA]; exact hk)
  have Bz : ∀ k, L ≤ k → co K B k = K.zero := fun k hk => HeatLR.co_out K B k (by rw [hB]; exact hk)
  have gz : ∀ k, L ≤ k → gfac K O F A B k = K.zero := fun k hk => by unfold gfac; rw [Az k hk]; lib_ring
  have gnn : ∀ k, O.le K.zero (gfac K O F A B k) := fun k => by
    cases Nat.lt_or_ge k L with
    | inl h => exact O.mul_nonneg _ _ (hAn k) (ginn k h)
    | inr h => rw [gz k h]; exact O.le_refl _
  refine ⟨fun k => ?_, gnn, fun k => ?_⟩
  · cases Nat.lt_or_ge k L with
    | inl h =>
      unfold gfac
      rw [show K.mul (co K B k) (K.mul (co K A k) (F.inv (co K B k))) = K.mul (co K A k) (K.mul (co K B k) (F.inv (co K B k))) by lib_ring,
        F.mul_inv _ (hBp k h)]; lib_ring
    | inr h => rw [Az k h, Bz k h]; lib_ring
  · cases Nat.lt_or_ge (k + 1) L with
    | inr h => rw [gz (k + 1) h]; exact gnn k
    | inl h =>
      have hk : k < L := Nat.lt_of_succ_lt h
      have l := hlr k h
      unfold DecLR.LRat at l
      -- multiply A_{k+1} B_k ≤ A_k B_{k+1} by B_k⁻¹ B_{k+1}⁻¹
      have s := O.mul_le_mul_right _ _ (K.mul (F.inv (co K B k)) (F.inv (co K B (k + 1)))) l
        (O.mul_nonneg _ _ (ginn k hk) (ginn (k + 1) h))
      unfold gfac
      have e1 := F.mul_inv _ (hBp k hk)
      have e2 := F.mul_inv _ (hBp (k + 1) h)
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
      · rw [show K.mul (K.mul (co K A (k + 1)) (co K B k)) (K.mul (F.inv (co K B k)) (F.inv (co K B (k + 1))))
          = K.mul (K.mul (co K A (k + 1)) (F.inv (co K B (k + 1)))) (K.mul (co K B k) (F.inv (co K B k))) by lib_ring, e1]
        lib_ring
      · rw [show K.mul (K.mul (co K A k) (co K B (k + 1))) (K.mul (F.inv (co K B k)) (F.inv (co K B (k + 1))))
          = K.mul (K.mul (co K A k) (F.inv (co K B k))) (K.mul (co K B (k + 1)) (F.inv (co K B (k + 1)))) by lib_ring, e2]
        lib_ring

theorem len_prodL (X : List R) (M : Nat) : (L1Full.prodL K X M).length = 2 * M + 3 := by
  unfold L1Full.prodL; rw [OneStep.len_listF]

/-- **G60 (c)**: two products of a weight below K_{P⁴} lie below K_P -/
theorem two_products (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h2P : O.le (K.mul (cN K 2) P) K.one)
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K (L1Full.prodL K Xl M) (L1Full.prodL K Xl M)) (HeatLRUpperK.kQ K P) n := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have P2ne := HeatGood.pw_ne K O h1 P hP0 hPne h10 2
  have hP1 : O.le P K.one := by
    have a := O.mul_le_mul_right _ _ P (SU2CharExp.cN_mono K O h1 1 2 (by decide)) hP0
    rw [show K.mul (cN K 1) P = P by unfold cN; lib_ring] at a
    exact O.le_trans _ _ _ a h2P
  -- 2P² ≤ 1
  have h2P2 : O.le (K.mul (cN K 2) (pwR K P 2)) K.one := by
    have a := O.mul_le_mul_right _ _ (K.mul (cN K 2) P) hP1 (O.mul_nonneg _ _ (nn 2) hP0)
    rw [K.one_mul, show K.mul P (K.mul (cN K 2) P) = K.mul (cN K 2) (pwR K P 2) by
      show _ = K.mul (cN K 2) (K.mul (K.mul K.one P) P); lib_ring] at a
    exact O.le_trans _ _ _ a h2P
  -- step 1: X·X ≼ K_{P²}
  have s1 := HeatFirstStep.first_step K O F h1 h10 (pwR K P 2) P20 P2ne h2P2 Xl hXg M hX g hg hg0 hxy
  -- Y = X·X as a list, v-good, length 2M+3
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have hYl := len_prodL K Xl M
  have coY := L1Full.co_prodL K Xl M hX
  -- B = K_{P²} truncated to length 2M+3
  have hBl := SecondRing.len_heat K (pwR K P 2) (2 * M + 3) 0
  have Bco : ∀ k, k < 2 * M + 3 → co K (HeatDec.heat K (pwR K P 2) 0 (2 * M + 3)) k = HeatLRUpperK.kQ K (pwR K P 2) k :=
    fun k hk => by rw [HeatGood.coY K (pwR K P 2) (2 * M + 3) k hk]; rfl
  have ⟨yb, _, _, _⟩ := hYg
  have fac := lr_factor K O F (L1Full.prodL K Xl M) (HeatDec.heat K (pwR K P 2) 0 (2 * M + 3)) (2 * M + 3) hYl hBl yb
    (HeatGood.co_nn K O h1 (pwR K P 2) P20 (2 * M + 3))
    (fun k hk => by
      rw [HeatGood.coY K (pwR K P 2) (2 * M + 3) k hk]; unfold HalfRatio.Yh; intro e
      exact HeatGood.pw_ne K O h1 (pwR K P 2) P20 P2ne h10 _ (O.pos_mul_eq_zero _ _ (nn _) (GridQ.cN_pos K O h1 h10 k) e))
    (fun m hm => by
      have t := s1 m
      unfold DecLR.LRat at t ⊢
      rw [coY (m + 1), coY m, Bco m (Nat.lt_of_succ_lt hm), Bco (m + 1) hm]
      exact t)
  obtain ⟨fx, fn, fd⟩ := fac
  exact HeatFirstStep.first_step K O F h1 h10 P hP0 hPne h2P (L1Full.prodL K Xl M) hYg (2 * M + 1) hYl _ fd fn fx n

end HeatSecondStep

#print axioms HeatSecondStep.lr_factor
#print axioms HeatSecondStep.len_prodL
#print axioms HeatSecondStep.two_products
