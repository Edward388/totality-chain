/-
  ym/FlowHeat — T45, G44: starting from the heat-kernel weight itself, the 4D Migdal–Kadanoff flow stays in the
  class of FlowIter at every step: for q = P^4 with 0 < P, 2P <= 1, every length M+2 and every k,
  mk^k(K_q) is v-good, has a_n = X_n/(n+1) nonincreasing and X_k = K_q·g_k with g_k >= 0 nonincreasing.
  (The heat list is v-good by HeatGood.heat_good and its a_n = q^{n(n+2)} is nonincreasing for q <= 1.)
  Lean 4 core only, no axioms.
-/
import ym.FlowIter
import ym.GKS

namespace FlowHeat

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw1 : ∀ k, pwR K K.one k = K.one
  | 0 => rfl
  | k + 1 => by
    show K.mul (pwR K K.one k) K.one = K.one
    rw [pw1 k]; lib_ring

theorem pw_le1 (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (k : Nat) :
    O.le (pwR K q k) K.one := by
  have t := SU2Strong4D.pw_mono K O h1 q K.one hq0 hq1 k
  rw [pw1] at t
  exact t

theorem sq_le (a : R) (ha0 : O.le K.zero a) (ha1 : O.le a K.one) : O.le (pwR K a 2) a := by
  have t := O.mul_le_mul_right _ _ a ha1 ha0
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (K.mul K.one a) a = K.mul a a; lib_ring
  · lib_ring

/-- the heat list has a_n = q^{n(n+2)} nonincreasing -/
theorem heat_anoninc (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L : Nat) :
    FlowStep.ANoninc K O (HeatDec.heat K q 0 L) := by
  intro k
  have nn := fun j => SU2CharExp.cN_nn K O h1 j
  cases Nat.lt_or_ge (k + 1) L with
  | inl h =>
    rw [HeatGood.coY K q L (k + 1) h, HeatGood.coY K q L k (Nat.lt_of_succ_lt h)]
    show O.le (K.mul (K.mul (cN K (k + 1 + 1)) (pwR K q ((k + 1) * (k + 1 + 2)))) (cN K (k + 1)))
      (K.mul (K.mul (cN K (k + 1)) (pwR K q (k * (k + 2)))) (cN K (k + 2)))
    rw [show (k + 1) * (k + 1 + 2) = k * (k + 2) + (k + k + 3) by lib_nat, GKS.pwR_add]
    have b := pw_le1 K O h1 q hq0 hq1 (k + k + 3)
    have c0 : O.le K.zero (K.mul (K.mul (cN K (k + 1)) (cN K (k + 2))) (pwR K q (k * (k + 2)))) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (AreaLower.pw_nn K O q hq0 h1 _)
    have t := O.mul_le_mul_right _ _ _ b c0
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_))
    · show _ = K.mul (pwR K q (k + k + 3)) (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1 + 1))) (pwR K q (k * (k + 2))))
      lib_ring
    · show K.mul K.one (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1 + 1))) (pwR K q (k * (k + 2))))
        = K.mul (K.mul (cN K (k + 1)) (pwR K q (k * (k + 2)))) (cN K (k + 1 + 1))
      lib_ring
  | inr h =>
    rw [HeatGood.co_zero K q L (k + 1) h, show K.mul K.zero (cN K (k + 1)) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (HeatGood.co_nn K O h1 q hq0 L k) (nn _)

/-- **the MK flow from the heat-kernel weight stays in the class at every step** -/
theorem flow_heat (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h2P : O.le (K.mul (cN K 2) P) K.one) (M k : Nat) :
    FlowIter.Cls K O (pwR K (pwR K P 2) 2)
      (FlowIter.itX K O F (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M k) (FlowIter.itM M k) := by
  have nn := fun j => SU2CharExp.cN_nn K O h1 j
  have hP1 : O.le P K.one := by
    have a := O.mul_le_mul_right _ _ P (SU2CharExp.cN_mono K O h1 1 2 (by decide)) hP0
    rw [show K.mul (cN K 1) P = P by unfold cN; lib_ring] at a
    exact O.le_trans _ _ _ a h2P
  have P20 := AreaLower.pw_nn K O P hP0 h1 2
  have hP2 : O.le (pwR K P 2) P := sq_le K O P hP0 hP1
  have q0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ P20 h1 2
  have hq2 : O.le (pwR K (pwR K P 2) 2) (pwR K P 2) := sq_le K O _ P20 (O.le_trans _ _ _ hP2 hP1)
  have hqP : O.le (pwR K (pwR K P 2) 2) P := O.le_trans _ _ _ hq2 hP2
  have hq1 : O.le (pwR K (pwR K P 2) 2) K.one := O.le_trans _ _ _ hqP hP1
  have qne : pwR K (pwR K P 2) 2 ≠ K.zero :=
    HeatGood.pw_ne K O h1 _ P20 (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
  have hqq : O.le (pwR K (pwR K (pwR K P 2) 2) 2) P :=
    O.le_trans _ _ _ (sq_le K O _ q0 hq1) hqP
  have h2 : O.le (K.mul (cN K 2) (pwR K (pwR K (pwR K P 2) 2) 2)) K.one := by
    have a := O.mul_le_mul_right _ _ (cN K 2) hqq (nn 2)
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) h2P))
    · lib_ring
    · lib_ring
  have h0 : FlowIter.Cls K O (pwR K (pwR K P 2) 2) (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) M :=
    ⟨HeatGood.heat_good K O h1 h10 _ q0 hq1 qne h2 (M + 2), heat_anoninc K O h1 _ q0 hq1 (M + 2),
      SecondRing.len_heat K _ (M + 2) 0, fun _ => K.one, fun _ => O.le_refl _, fun _ => h1, fun j => by
        show co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j = K.mul (co K (HeatDec.heat K (pwR K (pwR K P 2) 2) 0 (M + 2)) j) K.one
        lib_ring⟩
  exact FlowIter.flow_iter K O F h1 h10 P hP0 hPne h2P _ M h0 k

end FlowHeat

#print axioms FlowHeat.pw1
#print axioms FlowHeat.pw_le1
#print axioms FlowHeat.sq_le
#print axioms FlowHeat.heat_anoninc
#print axioms FlowHeat.flow_heat
