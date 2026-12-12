/-
  ym/Flow95 — T45, G56b–d (heat-lr-mk, heat-lr-mk-iter) raised to P ≤ 0.95: one Migdal–Kadanoff step keeps a v-good
  weight below the heat list K_q (q = P⁴), and the 4D MK flow from the heat-kernel weight stays in the class at every
  step, for 0 < P, 20P ≤ 19 and truncation lengths M + 2 with M ≥ 12 (Flow8 had 5P ≤ 4 and every length).
  Same proofs as Flow8 with HeatLRHead.lr_upper_all4 for the heat-lr input and HeatGoodL.heat_goodG for the
  v-goodness of the long heat lists (the edge bound needs the length).
  Lean 4 core only, no axioms.
-/
import ym.HeatGoodL
import ym.HeatLRHead
import ym.Flow8

namespace Flow95

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a·Q^k ≤ b from 20Q ≤ 19 and the integer check a·19^k ≤ b·20^k -/
theorem pwc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (a b k : Nat) (hpos : 1 ≤ 20 ^ k) (hab : a * 19 ^ k ≤ b * 20 ^ k) :
    O.le (K.mul (cN K a) (pwR K Q k)) (cN K b) := by
  have y0 : O.le K.zero (K.mul (cN K 20) Q) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 20) hQ0
  have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h19 k
  rw [GKS2.pwR_mul K, PairNMidE.pw_cN K, PairNMidE.pw_cN K] at pm
  have c := N0CellD.one_le_cN K O h1 (20 ^ k) hpos
  apply O.pos_cancel _ _ (cN K (20 ^ k)) (O.le_trans _ _ _ h1 c) (N0CellD.ne_of_one_le K O h1 h10 _ c)
  have m := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 a) pm
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (O.le_trans _ _ _
    (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K a (19 ^ k)).symm)
    (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hab) (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K b (20 ^ k))))))
  generalize cN K a = u; generalize cN K (20 ^ k) = v; generalize pwR K Q k = p; lib_ring

theorem pw_anti (h1 : O.le K.zero K.one) (P : R) (hP0 : O.le K.zero P) (hP1 : O.le P K.one) (a b : Nat) :
    O.le (pwR K P (a + b)) (pwR K P a) := by
  rw [DiagStep.pw_split K P a b (a + b) rfl]
  have t := N0CellC.mul_le_l K O _ _ _ (AreaLower.pw_nn K O P hP0 h1 a) (Tail.pw_le_one K O h1 P hP0 hP1 b)
  exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by generalize pwR K P a = u; lib_ring))

theorem le_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) : O.le Q K.one := by
  have t := pwc K O h1 h10 Q hQ0 h19 1 1 1 (by decide) (by decide)
  rw [SU2CharExp.cN_one K] at t
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) t
  show Q = K.mul K.one (K.mul K.one Q); lib_ring

/-- a heat list whose square parameter is P^{e+4} is v-good at every length M + 2, M ≥ 12 -/
theorem heat_good95 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (h19 : O.le (K.mul (cN K 20) P) (cN K 19)) (q : R) (hq0 : O.le K.zero q) (hqne : q ≠ K.zero) (e : Nat)
    (he : pwR K q 2 = pwR K P (e + 4)) (M : Nat) (hM : 12 ≤ M) : L1Full.Good K O (HeatDec.heat K q 0 (M + 2)) := by
  have hP1 := le_one K O h1 h10 P hP0 h19
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have hQ1 : O.le (pwR K q 2) K.one := by rw [he]; exact Tail.pw_le_one K O h1 P hP0 hP1 _
  have hb : O.le (K.mul (cN K ((11 + 3) * (11 + 3))) (pwR K (pwR K q 2) (2 * 11 + 5))) K.one := by
    rw [he, Migdal.pw_pw K P (e + 4) (2 * 11 + 5), show (e + 4) * (2 * 11 + 5) = 108 + 27 * e by lib_nat]
    have a := N0CellC.mul_le_l K O _ _ _ (nn ((11 + 3) * (11 + 3))) (pw_anti K O h1 P hP0 hP1 108 (27 * e))
    exact O.le_trans _ _ _ a (O.le_trans _ _ _ (pwc K O h1 h10 P hP0 h19 _ 1 108 (by decide) (by decide))
      (N0Close.le_eq K O _ _ (SU2CharExp.cN_one K)))
  have hr : O.le (K.mul (cN K ((11 + 4) * (11 + 4))) (K.mul (pwR K q 2) (pwR K q 2))) (cN K ((11 + 3) * (11 + 3))) := by
    rw [he, (DiagStep.pw_split K P (e + 4) (e + 4) (8 + 2 * e) (by lib_nat)).symm]
    have a := N0CellC.mul_le_l K O _ _ _ (nn ((11 + 4) * (11 + 4))) (pw_anti K O h1 P hP0 hP1 8 (2 * e))
    exact O.le_trans _ _ _ a (pwc K O h1 h10 P hP0 h19 _ _ 8 (by decide) (by decide))
  obtain ⟨d, hd⟩ := Nat.le.dest hM
  have ex : M + 2 = 11 + d + 3 := by rw [← hd]; lib_nat
  rw [ex]
  exact HeatGoodL.heat_goodG K O h1 h10 q hq0 hQ1 hqne 11 hb hr d

/-- **G60 (a) at Q ≤ 0.95**: one product of a weight below K_{Q²} lies below K_Q, at every level (length ≥ 14) -/
theorem first_step95 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2) (hM : 12 ≤ M)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K Q 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K Xl Xl) (HeatLRUpperK.kQ K Q) n := by
  have ⟨xb, _, _, _⟩ := hXg
  have hQ1 := le_one K O h1 h10 Q hQ0 h19
  have q0 := AreaLower.pw_nn K O Q hQ0 h1 2
  have qne := HeatGood.pw_ne K O h1 Q hQ0 hQne h10 2
  have hGood := heat_good95 K O h1 h10 Q hQ0 h19 (pwR K Q 2) q0 qne 0
    (by rw [Migdal.pw_pw K Q 2 2]) M hM
  have Cnn := fun t => SecondRingA1.C_nn K O h1 (SecondRingC1.hH K Q) (SecondRingC1.hH_nn K O h1 Q hQ0) (M + 2) t
  have xxn := fun t => HeatL1All.cgc_nn K O Xl Xl (M + 1) hX xb xb t
  cases Nat.lt_or_ge (n + 1) (2 * M + 3) with
  | inl h =>
    have h1' := HeatL1All.l1_all K O F Xl _ hXg hGood M hX (SecondRing.len_heat K (pwR K Q 2) (M + 2) 0) g hg hg0 hxy n
    rw [HeatFirstStep.heat_C, HeatFirstStep.heat_C] at h1'
    exact HeatFirstStep.lr_at K O (cgc K Xl Xl) (SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2)) (HeatLRUpperK.kQ K Q) n
      (Cnn n) (Cnn (n + 1))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M n (Nat.le_of_succ_le (Nat.le_of_lt_succ h)))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M (n + 1) (Nat.le_of_lt_succ h))
      (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 n) h1'
      (HeatLRHead.lr_upper_all4 K O h1 h10 Q hQ0 hQ1 hQne h19 n (M + 2))
  | inr h =>
    unfold DecLR.LRat
    rw [L1Full.cgc_far K Xl M hX (n + 1) h, show K.mul K.zero (HeatLRUpperK.kQ K Q n) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 (n + 1))

theorem le12 (M : Nat) (hM : 12 ≤ M) : 12 ≤ 2 * M + 1 :=
  Nat.le_trans hM (Nat.le_trans (Nat.le_add_right M (M + 1)) (Nat.le_of_eq (by lib_nat)))

/-- two bond-moving products at P ≤ 0.95 -/
theorem two_products95 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h19 : O.le (K.mul (cN K 20) P) (cN K 19))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2) (hM : 12 ≤ M)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K (L1Full.prodL K Xl M) (L1Full.prodL K Xl M)) (HeatLRUpperK.kQ K P) n := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have P2ne := HeatGood.pw_ne K O h1 P hP0 hPne h10 2
  have hP1 := le_one K O h1 h10 P hP0 h19
  have h192 : O.le (K.mul (cN K 20) (pwR K P 2)) (cN K 19) :=
    O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (nn 20) (FlowHeat.sq_le K O P hP0 hP1)) h19
  have s1 := first_step95 K O F h1 h10 (pwR K P 2) P20 P2ne h192 Xl hXg M hX hM g hg hg0 hxy
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have hYl := HeatSecondStep.len_prodL K Xl M
  have coY := L1Full.co_prodL K Xl M hX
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
  exact first_step95 K O F h1 h10 P hP0 hPne h19 (L1Full.prodL K Xl M) hYg (2 * M + 1) hYl (le12 M hM) _ fd fn fx n

theorem mk_class95 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h19 : O.le (K.mul (cN K 20) P) (cN K 19))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2) (hM : 12 ≤ M)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    O.le (K.mul (co K (decM K O F 0 (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1))) (n + 1))
        (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (4 * M + 5)) n))
      (K.mul (co K (decM K O F 0 (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1))) n)
        (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (4 * M + 5)) (n + 1))) := by
  have hYl := HeatSecondStep.len_prodL K (L1Full.prodL K Xl M) (2 * M + 1)
  have hY1 := HeatSecondStep.len_prodL K Xl M
  have coA := L1Full.co_prodL K (L1Full.prodL K Xl M) (2 * M + 1) hY1
  have hYg := L1Full.Good_prod K O Xl hXg M hX F
  have ⟨yb, _, _, _⟩ := hYg
  have Ann : ∀ t, O.le K.zero (co K (L1Full.prodL K (L1Full.prodL K Xl M) (2 * M + 1)) t) := fun t => by
    rw [coA t]; exact HeatL1All.cgc_nn K O _ _ (2 * M + 2) hY1 yb yb t
  have tp := two_products95 K O F h1 h10 P hP0 hPne h19 Xl hXg M hX hM g hg hg0 hxy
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

theorem itM_ge (M : Nat) (hM : 12 ≤ M) : ∀ k, 12 ≤ FlowIter.itM M k
  | 0 => hM
  | k + 1 => by
    have a : ∀ x : Nat, x ≤ 4 * x + 3 := fun x => Nat.le_trans (Nat.le_add_right x (3 * x + 3)) (Nat.le_of_eq (by lib_nat))
    show 12 ≤ 4 * FlowIter.itM M k + 3
    exact Nat.le_trans (itM_ge M hM k) (a _)

theorem flow_iter95 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h19 : O.le (K.mul (cN K 20) P) (cN K 19)) (X : List R) (M : Nat) (hM : 12 ≤ M)
    (h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) X M) :
    ∀ k, FlowIter.Cls K O (pwR K (pwR K P 2) 2) (FlowIter.itX K O F X M k) (FlowIter.itM M k)
  | 0 => h0
  | k + 1 => by
    have ⟨hg, ha, hl, g, gdec, gnn, gxy⟩ := flow_iter95 F h1 h10 P hP0 hPne h19 X M hM h0 k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    have hq0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ (AreaLower.pw_nn K O P hP0 h1 2) h1 2
    have hqne : pwR K (pwR K P 2) 2 ≠ K.zero :=
      HeatGood.pw_ne K O h1 _ (AreaLower.pw_nn K O P hP0 h1 2) (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
    have hlen : (FlowIter.itX K O F X M (k + 1)).length = 4 * FlowIter.itM M k + 5 := FlowStep.len_mk K O F _ _
    have lr := fun n => mk_class95 K O F h1 h10 P hP0 hPne h19 _ hg _ hl (itM_ge M hM k) g gdec gnn gxy n
    obtain ⟨g', gd', gn', gx'⟩ := FlowIter.ratio_form K O F h1 h10 _ hq0 hqne (FlowIter.itX K O F X M (k + 1)) (4 * FlowIter.itM M k + 5) hlen
      fs.1.1 lr
    exact ⟨fs.1, fs.2, hlen, g', gd', gn', gx'⟩

/-- **the MK flow from the heat-kernel weight stays in the class at every step, P ≤ 0.95** -/
theorem flow_heat95 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h19 : O.le (K.mul (cN K 20) P) (cN K 19)) (M k : Nat) (hM : 12 ≤ M) :
    FlowIter.Cls K O (pwR K (pwR K P 2) 2)
      (FlowIter.itX K O F (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M k) (FlowIter.itM M k) := by
  have hP1 := le_one K O h1 h10 P hP0 h19
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have q0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ P20 h1 2
  have hq1 : O.le (pwR K (pwR K P 2) 2) K.one := Tail.pw_le_one K O h1 _ P20 (Tail.pw_le_one K O h1 P hP0 hP1 2) 2
  have qne : pwR K (pwR K P 2) 2 ≠ K.zero :=
    HeatGood.pw_ne K O h1 _ P20 (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
  have hG := heat_good95 K O h1 h10 P hP0 h19 (pwR K (pwR K P 2) 2) q0 qne 4
    (by rw [Migdal.pw_pw K (pwR K P 2) 2 2, Migdal.pw_pw K P 2 (2 * 2)]) M hM
  have h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M :=
    ⟨hG, FlowHeat.heat_anoninc K O h1 _ q0 hq1 (M + 2),
      SecondRing.len_heat K _ (M + 2) 0, fun _ => K.one, fun _ => O.le_refl _, fun _ => h1, fun j => by
        show co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j) K.one
        lib_ring⟩
  exact flow_iter95 K O F h1 h10 P hP0 hPne h19 _ M hM h0 k

end Flow95

#print axioms Flow95.pwc
#print axioms Flow95.pw_anti
#print axioms Flow95.le_one
#print axioms Flow95.heat_good95
#print axioms Flow95.first_step95
#print axioms Flow95.le12
#print axioms Flow95.two_products95
#print axioms Flow95.mk_class95
#print axioms Flow95.itM_ge
#print axioms Flow95.flow_iter95
#print axioms Flow95.flow_heat95
