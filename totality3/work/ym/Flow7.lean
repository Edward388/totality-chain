/-
  ym/Flow7 — T45, G60 (heat-lr-mk, heat-lr-mk-iter) raised to P ≤ 0.7: one Migdal–Kadanoff step keeps a v-good weight
  below the heat list K_q (q = P⁴), and the 4D MK flow from the heat-kernel weight stays in the class at every step,
  for 0 < P, 10P ≤ 7 (was 2P ≤ 1). Same proofs as HeatMKClass.mk_class, FlowIter.flow_iter, FlowHeat.flow_heat with
  HeatSecond7.two_products7 in place of HeatSecondStep.two_products.
  Lean 4 core only, no axioms.
-/
import ym.HeatSecond7
import ym.FlowHeat

namespace Flow7

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section
open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

theorem mk_class7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h7 : O.le (K.mul (cN K 10) P) (cN K 7))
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
  have tp := HeatSecond7.two_products7 K O F h1 h10 P hP0 hPne h7 Xl hXg M hX g hg hg0 hxy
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
  have d := DecLR.dec_LR_heat K O F h1 h10 P hP0 _ (4 * M + 5) Ann (HeatMKClass.w_nn K O F h1 h10) h n
  rw [Migdal.pw_pw K P 2 2] at ⊢
  exact d

end

section
open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

theorem flow_iter7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h7 : O.le (K.mul (cN K 10) P) (cN K 7)) (X : List R) (M : Nat)
    (h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) X M) :
    ∀ k, FlowIter.Cls K O (pwR K (pwR K P 2) 2) (FlowIter.itX K O F X M k) (FlowIter.itM M k)
  | 0 => h0
  | k + 1 => by
    have ⟨hg, ha, hl, g, gdec, gnn, gxy⟩ := flow_iter7 F h1 h10 P hP0 hPne h7 X M h0 k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    have hq0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ (AreaLower.pw_nn K O P hP0 h1 2) h1 2
    have hqne : pwR K (pwR K P 2) 2 ≠ K.zero :=
      HeatGood.pw_ne K O h1 _ (AreaLower.pw_nn K O P hP0 h1 2) (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
    have hlen : (FlowIter.itX K O F X M (k + 1)).length = 4 * FlowIter.itM M k + 5 := FlowStep.len_mk K O F _ _
    have lr := fun n => mk_class7 K O F h1 h10 P hP0 hPne h7 _ hg _ hl g gdec gnn gxy n
    obtain ⟨g', gd', gn', gx'⟩ := FlowIter.ratio_form K O F h1 h10 _ hq0 hqne (FlowIter.itX K O F X M (k + 1)) (4 * FlowIter.itM M k + 5) hlen
      fs.1.1 lr
    exact ⟨fs.1, fs.2, hlen, g', gd', gn', gx'⟩

theorem flow_heat7 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h7 : O.le (K.mul (cN K 10) P) (cN K 7)) (M k : Nat) :
    FlowIter.Cls K O (pwR K (pwR K P 2) 2)
      (FlowIter.itX K O F (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M k) (FlowIter.itM M k) := by
  have nn := fun j => SU2CharExp.cN_nn K O h1 j
  have hP1 : O.le P K.one := (PairN.small_facts K O h1 h10 P hP0 h7).1
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have hP2 : O.le (pwR K P 2) P := FlowHeat.sq_le K O P hP0 hP1
  have q0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ P20 h1 2
  have hq2 : O.le (pwR K (pwR K P 2) 2) (pwR K P 2) := FlowHeat.sq_le K O _ P20 (O.le_trans _ _ _ hP2 hP1)
  have hqP : O.le (pwR K (pwR K P 2) 2) P := O.le_trans _ _ _ hq2 hP2
  have hq1 : O.le (pwR K (pwR K P 2) 2) K.one := O.le_trans _ _ _ hqP hP1
  have qne : pwR K (pwR K P 2) 2 ≠ K.zero :=
    HeatGood.pw_ne K O h1 _ P20 (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
  have c50 := N0CellD.one_le_cN K O h1 50 (by decide)
  have h2P2 : O.le (K.mul (cN K 2) (pwR K P 2)) K.one := by
    apply O.pos_cancel _ _ (cN K 50) (O.le_trans _ _ _ h1 c50) (N0CellD.ne_of_one_le K O h1 h10 _ c50)
    have s := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 10) hP0) h7
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s
      (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 49 50 (by decide))
        (TripleE.le_of_eq' K O _ _ (K.one_mul _).symm))))
    · show K.mul (K.mul (cN K 2) (K.mul (K.mul K.one P) P)) (cN K 50) = _
      unfold cN; lib_ring
    · exact (SU2CharExp.cN_mul K 7 7).symm
  have hqq : O.le (pwR K (pwR K (pwR K P 2) 2) 2) (pwR K P 2) :=
    O.le_trans _ _ _ (FlowHeat.sq_le K O _ q0 hq1) hq2
  have h2 : O.le (K.mul (cN K 2) (pwR K (pwR K (pwR K P 2) 2) 2)) K.one :=
    O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (nn 2) hqq) h2P2
  have h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M :=
    ⟨HeatGood.heat_good K O h1 h10 _ q0 hq1 qne h2 (M + 2), FlowHeat.heat_anoninc K O h1 _ q0 hq1 (M + 2),
      SecondRing.len_heat K _ (M + 2) 0, fun _ => K.one, fun _ => O.le_refl _, fun _ => h1, fun j => by
        show co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j) K.one
        lib_ring⟩
  exact flow_iter7 K O F h1 h10 P hP0 hPne h7 _ M h0 k

end

end Flow7

#print axioms Flow7.mk_class7
#print axioms Flow7.flow_iter7
#print axioms Flow7.flow_heat7
