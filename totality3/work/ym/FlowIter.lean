/-
  ym/FlowIter — T45, G44/G60: the 4D Migdal–Kadanoff flow keeps, at every step k, the class
    "v-good, a_n = X_n/(n+1) nonincreasing, and X_k = K_q·g_k with g_k >= 0 nonincreasing"  (q = P^4, 0 < 2P <= 1),
  i.e. X_k stays below the heat list K_q in LR order at every step, for every starting length.
  Step: FlowStep.flow_step (class) and HeatMKClass.mk_class (LR comparison), turned back into the ratio form
  g = X / K_q (ratio_form). Lean 4 core only, no axioms.
-/
import ym.FlowStep
import ym.HeatMKClass

namespace FlowIter

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)
include F

/-- divide a cross-multiplied inequality by two positive elements -/
theorem div_le (A B c1 c2 : R) (hc1 : O.le K.zero c1) (hc2 : O.le K.zero c2) (n1 : c1 ≠ K.zero) (n2 : c2 ≠ K.zero)
    (h : O.le (K.mul A c1) (K.mul B c2)) : O.le (K.mul A (F.inv c2)) (K.mul B (F.inv c1)) := by
  have w := O.mul_le_mul_right _ _ (K.mul (F.inv c1) (F.inv c2)) h (O.mul_nonneg _ _ (F.inv_pos _ hc1 n1) (F.inv_pos _ hc2 n2))
  have e1 : K.mul (K.mul A c1) (K.mul (F.inv c1) (F.inv c2)) = K.mul (K.mul A (F.inv c2)) (K.mul c1 (F.inv c1)) := by lib_ring
  have e2 : K.mul (K.mul B c2) (K.mul (F.inv c1) (F.inv c2)) = K.mul (K.mul B (F.inv c1)) (K.mul c2 (F.inv c2)) := by lib_ring
  rw [e1, e2, F.mul_inv c1 n1, F.mul_inv c2 n2] at w
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- the heat list has nonzero coefficients inside its length -/
theorem heat_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hqne : q ≠ K.zero)
    (L j : Nat) (h : j < L) : co K (HeatDec.heat K q 0 L) j ≠ K.zero := by
  rw [HeatGood.coY K q L j h]
  exact FlowStep.mul_ne K O F h10 _ _ (DimRow.cN_pos K O h1 h10 j) (HeatGood.pw_ne K O h1 q hq0 hqne h10 _)

/-- **LR comparison back to the ratio form**: W below the heat list of its own length gives W = K_q·g -/
theorem ratio_form (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hqne : q ≠ K.zero)
    (W : List R) (L : Nat) (hL : W.length = L) (hW0 : ∀ k, O.le K.zero (co K W k))
    (hlr : ∀ n, O.le (K.mul (co K W (n + 1)) (co K (HeatDec.heat K q 0 L) n))
      (K.mul (co K W n) (co K (HeatDec.heat K q 0 L) (n + 1)))) :
    ∃ g : Nat → R, (∀ m, O.le (g (m + 1)) (g m)) ∧ (∀ m, O.le K.zero (g m)) ∧
      (∀ k, co K W k = K.mul (co K (HeatDec.heat K q 0 L) k) (g k)) := by
  have Hnn : ∀ k, O.le K.zero (co K (HeatDec.heat K q 0 L) k) := fun k => HeatGood.co_nn K O h1 q hq0 L k
  have Wout : ∀ k, L ≤ k → co K W k = K.zero := fun k hk => HeatLR.co_out K W k (by rw [hL]; exact hk)
  refine ⟨fun k => K.mul (co K W k) (F.inv ((co K (HeatDec.heat K q 0 L) k))), fun m => ?_, fun m => ?_, fun k => ?_⟩
  · cases Nat.lt_or_ge (m + 1) L with
    | inl hm =>
      exact div_le K O F _ _ _ _ (Hnn m) (Hnn (m + 1)) (heat_ne K O F h1 h10 q hq0 hqne L m (Nat.lt_of_succ_lt hm))
        (heat_ne K O F h1 h10 q hq0 hqne L (m + 1) hm) (hlr m)
    | inr hm =>
      show O.le (K.mul (co K W (m + 1)) (F.inv ((co K (HeatDec.heat K q 0 L) (m + 1))))) (K.mul (co K W m) (F.inv ((co K (HeatDec.heat K q 0 L) m))))
      rw [Wout (m + 1) hm, show K.mul K.zero (F.inv ((co K (HeatDec.heat K q 0 L) (m + 1)))) = K.zero by lib_ring]
      cases Nat.lt_or_ge m L with
      | inl h => exact O.mul_nonneg _ _ (hW0 m) (F.inv_pos _ (Hnn m) (heat_ne K O F h1 h10 q hq0 hqne L m h))
      | inr h => rw [Wout m h, show K.mul K.zero (F.inv ((co K (HeatDec.heat K q 0 L) m))) = K.zero by lib_ring]; exact O.le_refl _
  · show O.le K.zero (K.mul (co K W m) (F.inv ((co K (HeatDec.heat K q 0 L) m))))
    cases Nat.lt_or_ge m L with
    | inl h => exact O.mul_nonneg _ _ (hW0 m) (F.inv_pos _ (Hnn m) (heat_ne K O F h1 h10 q hq0 hqne L m h))
    | inr h => rw [Wout m h, show K.mul K.zero (F.inv ((co K (HeatDec.heat K q 0 L) m))) = K.zero by lib_ring]; exact O.le_refl _
  · show co K W k = K.mul ((co K (HeatDec.heat K q 0 L) k)) (K.mul (co K W k) (F.inv ((co K (HeatDec.heat K q 0 L) k))))
    cases Nat.lt_or_ge k L with
    | inl h =>
      have e := F.mul_inv _ (heat_ne K O F h1 h10 q hq0 hqne L k h)
      have r : K.mul ((co K (HeatDec.heat K q 0 L) k)) (K.mul (co K W k) (F.inv ((co K (HeatDec.heat K q 0 L) k)))) = K.mul (co K W k) (K.mul ((co K (HeatDec.heat K q 0 L) k)) (F.inv ((co K (HeatDec.heat K q 0 L) k)))) := by lib_ring
      rw [r]
      show co K W k = K.mul (co K W k) (K.mul (co K (HeatDec.heat K q 0 L) k) (F.inv (co K (HeatDec.heat K q 0 L) k)))
      rw [e]; lib_ring
    | inr h => rw [Wout k h]; lib_ring

/-- the flow: lengths M_{k+1} = 4 M_k + 3 (so |X_{k+1}| = 4 M_k + 5) -/
def itM (M : Nat) : Nat → Nat
  | 0 => M
  | k + 1 => 4 * itM M k + 3

def itX (X : List R) (M : Nat) : Nat → List R
  | 0 => X
  | k + 1 => FlowStep.mk K O F (itX X M k) (itM M k)

/-- the invariant class at step k -/
def Cls (q : R) (X : List R) (M : Nat) : Prop :=
  L1Full.Good K O X ∧ FlowStep.ANoninc K O X ∧ X.length = M + 2 ∧
    ∃ g : Nat → R, (∀ m, O.le (g (m + 1)) (g m)) ∧ (∀ m, O.le K.zero (g m)) ∧
      (∀ k, co K X k = K.mul (co K (HeatDec.heat K q 0 (M + 2)) k) (g k))

/-- **the MK flow stays in the class at every step** (q = P⁴, 0 < P, 2P ≤ 1) -/
theorem flow_iter (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP0 : O.le K.zero P)
    (hPne : P ≠ K.zero) (h2P : O.le (K.mul (cN K 2) P) K.one) (X : List R) (M : Nat)
    (h0 : Cls K O (pwR K (pwR K P 2) 2) X M) :
    ∀ k, Cls K O (pwR K (pwR K P 2) 2) (itX K O F X M k) (itM M k)
  | 0 => h0
  | k + 1 => by
    have ⟨hg, ha, hl, g, gdec, gnn, gxy⟩ := flow_iter h1 h10 P hP0 hPne h2P X M h0 k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    have hq0 : O.le K.zero (pwR K (pwR K P 2) 2) := AreaLower.pw_nn K O _ (AreaLower.pw_nn K O P hP0 h1 2) h1 2
    have hqne : pwR K (pwR K P 2) 2 ≠ K.zero :=
      HeatGood.pw_ne K O h1 _ (AreaLower.pw_nn K O P hP0 h1 2) (HeatGood.pw_ne K O h1 P hP0 hPne h10 2) h10 2
    have hlen : (itX K O F X M (k + 1)).length = 4 * itM M k + 5 := FlowStep.len_mk K O F _ _
    have lr := fun n => HeatMKClass.mk_class K O F h1 h10 P hP0 hPne h2P _ hg _ hl g gdec gnn gxy n
    obtain ⟨g', gd', gn', gx'⟩ := ratio_form K O F h1 h10 _ hq0 hqne (itX K O F X M (k + 1)) (4 * itM M k + 5) hlen
      fs.1.1 lr
    exact ⟨fs.1, fs.2, hlen, g', gd', gn', gx'⟩

end FlowIter

#print axioms FlowIter.div_le
#print axioms FlowIter.heat_ne
#print axioms FlowIter.ratio_form
#print axioms FlowIter.flow_iter
