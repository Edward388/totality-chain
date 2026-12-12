/-
  ym/HeatSecond7 — T45, G60 (c) raised to P ≤ 0.7: two bond-moving products of a weight below K_{P⁴} lie below K_P
  for 0 < P, 10P ≤ 7 (was 2P ≤ 1), via HeatLR7G.first_step7 at P² and at P.
  Lean 4 core only, no axioms.
-/
import ym.HeatLR7G
import ym.HeatSecondStep

namespace HeatSecond7

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **G60 (c) at P ≤ 0.7**: two products of a weight below K_{P⁴} lie below K_P -/
theorem two_products7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h7 : O.le (K.mul (cN K 10) P) (cN K 7))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K (L1Full.prodL K Xl M) (L1Full.prodL K Xl M)) (HeatLRUpperK.kQ K P) n := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have P2ne := HeatGood.pw_ne K O h1 P hP0 hPne h10 2
  have hP1 : O.le P K.one := (PairN.small_facts K O h1 h10 P hP0 h7).1
  -- 10P² ≤ 7
  have h72 : O.le (K.mul (cN K 10) (pwR K P 2)) (cN K 7) := by
    have a := O.mul_le_mul_right _ _ P h7 hP0
    have b := N0CellC.mul_le_l K O _ _ _ (nn 7) hP1
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_)))
    · show K.mul (cN K 10) (K.mul (K.mul K.one P) P) = _
      generalize cN K 10 = c; lib_ring
    · generalize cN K 7 = c; lib_ring
  -- step 1: X·X ≼ K_{P²}
  have s1 := HeatLR7G.first_step7 K O F h1 h10 (pwR K P 2) P20 P2ne h72 Xl hXg M hX g hg hg0 hxy
  -- Y = X·X as a list, v-good, length 2M+3
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have hYl := HeatSecondStep.len_prodL K Xl M
  have coY := L1Full.co_prodL K Xl M hX
  -- B = K_{P²} truncated to length 2M+3
  have hBl := SecondRing.len_heat K (pwR K P 2) (2 * M + 3) 0
  have Bco : ∀ k, k < 2 * M + 3 → co K (HeatDec.heat K (pwR K P 2) 0 (2 * M + 3)) k = HeatLRUpperK.kQ K (pwR K P 2) k :=
    fun k hk => by rw [HeatGood.coY K (pwR K P 2) (2 * M + 3) k hk]; rfl
  have ⟨yb, _, _, _⟩ := hYg
  have fac := HeatSecondStep.lr_factor K O F (L1Full.prodL K Xl M) (HeatDec.heat K (pwR K P 2) 0 (2 * M + 3)) (2 * M + 3) hYl hBl yb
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
  exact HeatLR7G.first_step7 K O F h1 h10 P hP0 hPne h7 (L1Full.prodL K Xl M) hYg (2 * M + 1) hYl _ fd fn fx n

end HeatSecond7

#print axioms HeatSecond7.two_products7
