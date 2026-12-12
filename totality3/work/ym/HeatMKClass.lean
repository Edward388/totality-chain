/-
  ym/HeatMKClass — T45, G60 piece (d): one Migdal–Kadanoff step (two bond-moving products, then decimation)
  keeps a weight below the heat list K_{P⁴}: for 0 < P, 2P ≤ 1, if X is v-good of length M+2 with
  X = K_{P⁴}·g (g nonincreasing), then Z = decM((X·X)·(X·X)) satisfies Z ≼_LR K_{P⁴} at every level
  (against the heat list of the same length 4M+5). Lean 4 core only, no axioms.
-/
import ym.HeatSecondStep

namespace HeatMKClass

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem w_nn (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) :
    O.le K.zero (DecLR.w K O F n) := by
  unfold DecLR.w
  exact AreaLower.pw_nn K O _ (F.inv_pos _ (SU2CharExp.cN_nn K O h1 _) (GridQ.cN_pos K O h1 h10 n)) h1 3

/-- **G60 (d)**: one MK step keeps the class "below K_{P⁴}" (0 < P ≤ 1/2) -/
theorem mk_class (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h2P : O.le (K.mul (cN K 2) P) K.one)
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    O.le (K.mul (co K (decM K O F 0 (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1))) (n + 1))
        (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (4 * M + 5)) n))
      (K.mul (co K (decM K O F 0 (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1))) n)
        (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (4 * M + 5)) (n + 1))) := by
  have ⟨xb, _, _, _⟩ := hXg
  have hYl := HeatSecondStep.len_prodL K (L1Full.prodL K Xl M) (2 * M + 1)
  have hY1 := HeatSecondStep.len_prodL K Xl M
  have coA := L1Full.co_prodL K (L1Full.prodL K Xl M) (2 * M + 1) hY1
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have ⟨yb, _, _, _⟩ := hYg
  have Ann : ∀ t, O.le K.zero (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) t) := fun t => by
    rw [coA t]; exact HeatL1All.cgc_nn K O _ _ (2 * M + 2) hY1 yb yb t
  have tp := HeatSecondStep.two_products K O F h1 h10 P hP0 hPne h2P Xl hXg M hX g hg hg0 hxy
  have L5 : 2 * (2 * M + 1) + 3 = 4 * M + 5 := by lib_nat
  have h : ∀ m, O.le (K.mul (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) (m + 1)) (co K (HeatDec.heat K P 0 (4 * M + 5)) m))
      (K.mul (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) m) (co K (HeatDec.heat K P 0 (4 * M + 5)) (m + 1))) := by
    intro m
    cases Nat.lt_or_ge (m + 1) (4 * M + 5) with
    | inl hm =>
      have t := tp m
      unfold DecLR.LRat at t
      rw [coA (m + 1), coA m, HeatGood.coY K P (4 * M + 5) m (Nat.lt_of_succ_lt hm), HeatGood.coY K P (4 * M + 5) (m + 1) hm]
      exact t
    | inr hm =>
      rw [HeatLR.co_out K _ (m + 1) (by rw [hYl, L5]; exact hm),
        show K.mul K.zero (co K (HeatDec.heat K P 0 (4 * M + 5)) m) = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (Ann m) (HeatGood.co_nn K O h1 P hP0 (4 * M + 5) (m + 1))
  have d := DecLR.dec_LR_heat K O F h1 h10 P hP0 _ (4 * M + 5) Ann (w_nn K O F h1 h10) h n
  rw [Migdal.pw_pw K P 2 2] at ⊢
  exact d

end HeatMKClass

#print axioms HeatMKClass.w_nn
#print axioms HeatMKClass.mk_class
