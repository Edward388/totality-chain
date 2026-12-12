/-
  ym/SecondRing — T45, G44c (second bond move, link to certificates): the bond-moving coefficients of the truncated heat
  list, c_n = Σ_{j,k<L} cg(j,k,n) H_j H_k (H_j = (j+1) Q^{2j(j+2)}), as a monotone expression tree (MonoExpr), with
  ev = cgc. Lean 4 core only, no axioms.
-/
import ym.MonoExpr

namespace SecondRing

open YMChain LinkIntegral SU2Char MonoExpr QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def eSum (f : Nat → E) : Nat → E
  | 0 => .c 0
  | n + 1 => .add (eSum f n) (f n)

theorem ev_eSum (Q : R) (f : Nat → E) : ∀ n, ev K Q (eSum f n) = sumN K (fun j => ev K Q (f j)) n
  | 0 => rfl
  | n + 1 => by show K.add (ev K Q (eSum f n)) (ev K Q (f n)) = _; rw [ev_eSum Q f n]; rfl

def eH (j : Nat) : E := .mul (.c (j + 1)) (.pw .x (j * (j + 2) + j * (j + 2)))

def eC (L n : Nat) : E := eSum (fun j => eSum (fun k => .mul (.c (Fusion.cg j k n)) (.mul (eH j) (eH k))) L) L

theorem sumN_ext_lt (f g : Nat → R) : ∀ n, (∀ j, j < n → f j = g j) → sumN K f n = sumN K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n)
    rw [sumN_ext_lt f g n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem co_heat (q : R) : ∀ L m j, j < L → co K (HeatDec.heat K q m L) j = K.mul (cN K (m + j + 1)) (pwR K q ((m + j) * (m + j + 2)))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, m, 0, _ => by show K.mul (cN K (m + 1)) _ = _; rfl
  | L + 1, m, j + 1, h => by
    show co K (HeatDec.heat K q (m + 1) L) j = _
    rw [co_heat q L (m + 1) j (Nat.lt_of_succ_lt_succ h), show m + 1 + j = m + (j + 1) by lib_nat]

theorem len_heat (q : R) : ∀ L m, (HeatDec.heat K q m L).length = L
  | 0, _ => rfl
  | L + 1, m => congrArg Nat.succ (len_heat q L (m + 1))

theorem ev_eH (Q : R) (j : Nat) : ev K Q (eH j) = K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2))) := by
  show K.mul (cN K (j + 1)) (pwR K Q (j * (j + 2) + j * (j + 2))) = _
  rw [TripleCoef.pw2]

/-- **link**: the tree evaluates to the bond-moving coefficient of the truncated heat list -/
theorem ev_eC (Q : R) (L n : Nat) :
    ev K Q (eC L n) = MigdalCone.cgc K (HeatDec.heat K (K.mul Q Q) 0 L) (HeatDec.heat K (K.mul Q Q) 0 L) n := by
  unfold eC MigdalCone.cgc
  rw [ev_eSum, TripleA.dot_sumN, len_heat]
  apply sumN_ext_lt K _ _ L
  intro j hj
  rw [ev_eSum, TripleA.dot_sumN, len_heat, co_heat K _ L 0 j hj, ← sumN_mul]
  apply sumN_ext_lt K _ _ L
  intro k hk
  show K.mul (cN K (Fusion.cg j k n)) (K.mul (ev K Q (eH j)) (ev K Q (eH k))) = _
  rw [co_heat K _ L 0 k hk, ev_eH, ev_eH, Nat.zero_add, Nat.zero_add]
  lib_ring

/-- A = Σ_{j<M} c_j c_{j+1},  B = Σ_{j<M} c_j² -/
def eA (L M : Nat) : E := eSum (fun j => .mul (eC L j) (eC L (j + 1))) M
def eB (L M : Nat) : E := eSum (fun j => .mul (eC L j) (eC L j)) M
/-- second-ring inequality sides: 2 c₀ A² ≤ c₁ B² -/
def eLft (L M : Nat) : E := .mul (.c 2) (.mul (eC L 0) (.mul (eA L M) (eA L M)))
def eRgt (L M : Nat) : E := .mul (eC L 1) (.mul (eB L M) (eB L M))

/-- **G47: the bond-moving coefficients grow with the truncation** -/
theorem cgc_mono_L (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (L n : Nat) :
    O.le (MigdalCone.cgc K (HeatDec.heat K (K.mul Q Q) 0 L) (HeatDec.heat K (K.mul Q Q) 0 L) n)
      (MigdalCone.cgc K (HeatDec.heat K (K.mul Q Q) 0 (L + 1)) (HeatDec.heat K (K.mul Q Q) 0 (L + 1)) n) := by
  rw [← ev_eC, ← ev_eC]
  unfold eC
  rw [ev_eSum, ev_eSum]
  have nn : ∀ j k, O.le K.zero (ev K Q (E.mul (E.c (Fusion.cg j k n)) (E.mul (eH j) (eH k)))) := fun j k => ev_nn K O h1 Q hQ _
  have inner : ∀ j, O.le (ev K Q (eSum (fun k => E.mul (E.c (Fusion.cg j k n)) (E.mul (eH j) (eH k))) L))
      (ev K Q (eSum (fun k => E.mul (E.c (Fusion.cg j k n)) (E.mul (eH j) (eH k))) (L + 1))) := fun j => by
    show O.le _ (K.add _ _)
    have := O.add_le_add _ _ _ _ (O.le_refl (ev K Q (eSum (fun k => E.mul (E.c (Fusion.cg j k n)) (E.mul (eH j) (eH k))) L))) (nn j L)
    rw [DetChain.add_zero'] at this; exact this
  have s1 := TripleE.sumN_mono_lt K O _ _ L (fun j _ => inner j)
  refine O.le_trans _ _ _ s1 ?_
  show O.le _ (K.add _ _)
  have := O.add_le_add _ _ _ _ (O.le_refl (sumN K (fun j => ev K Q (eSum (fun k => E.mul (E.c (Fusion.cg j k n)) (E.mul (eH j) (eH k))) (L + 1))) L))
    (ev_nn K O h1 Q hQ (eSum (fun k => E.mul (E.c (Fusion.cg L k n)) (E.mul (eH L) (eH k))) (L + 1)))
  rw [DetChain.add_zero'] at this; exact this

/-- inner sum I_j(M) = Σ_{k<M} cg(j,k,n) H_j H_k -/
def eI (n j M : Nat) : E := eSum (fun k => .mul (.c (Fusion.cg j k n)) (.mul (eH j) (eH k))) M

theorem cg_one (h1 : O.le K.zero K.one) (j k n : Nat) : O.le (cN K (Fusion.cg j k n)) K.one := by
  have := SU2CharExp.cN_mono K O h1 _ _ (Fusion.cg_le_one j k n); rw [SU2CharExp.cN_one] at this; exact this

/-- I_j(M) ≤ H_j · Σ_{k<M} H_k -/
theorem inner_le (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (n j M : Nat) :
    O.le (ev K Q (eI n j M)) (K.mul (ev K Q (eH j)) (sumN K (fun k => ev K Q (eH k)) M)) := by
  unfold eI; rw [ev_eSum, ← sumN_mul]
  apply TripleE.sumN_mono_lt K O _ _ M
  intro k _
  show O.le (K.mul (cN K (Fusion.cg j k n)) (K.mul (ev K Q (eH j)) (ev K Q (eH k)))) _
  have := O.mul_le_mul_right _ _ _ (cg_one K O h1 j k n) (O.mul_nonneg _ _ (ev_nn K O h1 Q hQ (eH j)) (ev_nn K O h1 Q hQ (eH k)))
  rw [K.one_mul] at this; exact this

/-- **G49: truncation tail** c_n(L₁+d) ≤ c_n(L₁) + 2·S·T, S = Σ_{j<L₁+d} H_j, T = Σ_{j<d} H_{L₁+j} -/
theorem tail_split (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (n L1 d : Nat) :
    O.le (ev K Q (eC (L1 + d) n))
      (K.add (ev K Q (eC L1 n)) (K.add (K.mul (sumN K (fun j => ev K Q (eH j)) (L1 + d)) (sumN K (fun j => ev K Q (eH (L1 + j))) d))
        (K.mul (sumN K (fun j => ev K Q (eH j)) (L1 + d)) (sumN K (fun j => ev K Q (eH (L1 + j))) d)))) := by
  have Hn : ∀ j, O.le K.zero (ev K Q (eH j)) := fun j => ev_nn K O h1 Q hQ (eH j)
  generalize hS : sumN K (fun j => ev K Q (eH j)) (L1 + d) = S
  generalize hT : sumN K (fun j => ev K Q (eH (L1 + j))) d = T
  have S0 : O.le K.zero S := by rw [← hS]; exact TripleE.sumN_nn K O _ Hn _
  have T0 : O.le K.zero T := by rw [← hT]; exact TripleE.sumN_nn K O _ (fun j => Hn _) _
  -- split the outer sum
  show O.le (ev K Q (eSum (fun j => eI n j (L1 + d)) (L1 + d))) _
  rw [ev_eSum, TripleA.sumN_split K _ L1 d]
  -- first block: j < L1
  have b1 : O.le (sumN K (fun j => ev K Q (eI n j (L1 + d))) L1) (K.add (ev K Q (eC L1 n)) (K.mul S T)) := by
    have e : ∀ j, ev K Q (eI n j (L1 + d)) = K.add (ev K Q (eI n j L1))
        (sumN K (fun k => ev K Q (E.mul (E.c (Fusion.cg j (L1 + k) n)) (E.mul (eH j) (eH (L1 + k))))) d) := by
      intro j; unfold eI; rw [ev_eSum, ev_eSum, TripleA.sumN_split]
    have pt : ∀ j, j < L1 → O.le (ev K Q (eI n j (L1 + d))) (K.add (ev K Q (eI n j L1)) (K.mul T (ev K Q (eH j)))) := by
      intro j _
      rw [e j]
      refine O.add_le_add _ _ _ _ (O.le_refl _) ?_
      rw [K.mul_comm, ← hT, ← sumN_mul]
      apply TripleE.sumN_mono_lt K O _ _ d
      intro k _
      show O.le (K.mul (cN K (Fusion.cg j (L1 + k) n)) (K.mul (ev K Q (eH j)) (ev K Q (eH (L1 + k))))) _
      have := O.mul_le_mul_right _ _ _ (cg_one K O h1 j (L1 + k) n) (O.mul_nonneg _ _ (Hn j) (Hn (L1 + k)))
      rw [K.one_mul] at this; exact this
    have s := TripleE.sumN_mono_lt K O _ _ L1 pt
    rw [QBinom.sumN_add, sumN_mul] at s
    have SL : O.le (sumN K (fun j => ev K Q (eH j)) L1) S := by
      rw [← hS, TripleA.sumN_split K _ L1 d]
      have := O.add_le_add _ _ _ _ (O.le_refl (sumN K (fun j => ev K Q (eH j)) L1)) (TripleE.sumN_nn K O _ (fun j => Hn (L1 + j)) d)
      rw [DetChain.add_zero'] at this; exact this
    have t2 := O.mul_le_mul_right _ _ _ SL T0
    rw [K.mul_comm _ T, K.mul_comm S T] at t2
    have := O.add_le_add _ _ _ _ (O.le_refl (sumN K (fun j => ev K Q (eI n j L1)) L1)) t2
    refine O.le_trans _ _ _ s (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_))
    unfold eC; rw [ev_eSum, K.mul_comm T S]; rfl
  -- second block: j = L1 + j', I ≤ H_{L1+j'} · S
  have b2 : O.le (sumN K (fun j => ev K Q (eI n (L1 + j) (L1 + d))) d) (K.mul S T) := by
    have pt : ∀ j, j < d → O.le (ev K Q (eI n (L1 + j) (L1 + d))) (K.mul S (ev K Q (eH (L1 + j)))) := by
      intro j _
      have := inner_le K O h1 Q hQ n (L1 + j) (L1 + d)
      rw [hS, K.mul_comm] at this; exact this
    have s := TripleE.sumN_mono_lt K O _ _ d pt
    rw [sumN_mul, hT] at s; exact s
  have tot := O.add_le_add _ _ _ _ b1 b2
  refine O.le_trans _ _ _ tot (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

def CondH (Q : R) (m : Nat) : Prop := O.le (K.mul (cN K (2 * (m + 2))) (pwR K Q (4 * m + 6))) (cN K (m + 1))

theorem ratioH (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (m : Nat) (hc : CondH K O Q m) :
    O.le (K.add (ev K Q (eH (m + 1))) (ev K Q (eH (m + 1)))) (ev K Q (eH m)) := by
  unfold CondH at hc
  show O.le (K.add (K.mul (cN K (m + 1 + 1)) (pwR K Q ((m + 1) * (m + 1 + 2) + (m + 1) * (m + 1 + 2))))
    (K.mul (cN K (m + 1 + 1)) (pwR K Q ((m + 1) * (m + 1 + 2) + (m + 1) * (m + 1 + 2))))) (K.mul (cN K (m + 1)) (pwR K Q (m * (m + 2) + m * (m + 2))))
  rw [show (m + 1) * (m + 1 + 2) + (m + 1) * (m + 1 + 2) = (m * (m + 2) + m * (m + 2)) + (4 * m + 6) by lib_nat, GKS.pwR_add]
  have nX := AreaLower.pw_nn K O Q hQ h1 (m * (m + 2) + m * (m + 2))
  have s := O.mul_le_mul_right _ _ _ hc nX
  have e2 : cN K (2 * (m + 2)) = K.add (cN K (m + 1 + 1)) (cN K (m + 1 + 1)) := by rw [show 2 * (m + 2) = (m + 1 + 1) + (m + 1 + 1) by lib_nat, cN_add]
  rw [e2] at s
  generalize pwR K Q (m * (m + 2) + m * (m + 2)) = X at s nX ⊢
  generalize pwR K Q (4 * m + 6) = Y at s ⊢
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

theorem condH_up (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (n : Nat) (H : CondH K O Q n) : ∀ j, CondH K O Q (n + j) := by
  intro j
  unfold CondH at H ⊢
  refine GridQ.cancel K O F (cN K (n + 1)) _ _ (SU2CharExp.cN_nn K O h1 _) (GridQ.cN_pos K O h1 h10 n) ?_
  have nat : (n + 1) * (2 * (n + j + 2)) ≤ (n + j + 1) * (2 * (n + 2)) := Nat.le.intro (k := 2 * j) (by lib_nat)
  have c1 := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K (n + 1), SU2CharExp.cN_mul K (n + j + 1)] at c1
  have qm : O.le (pwR K Q (4 * (n + j) + 6)) (pwR K Q (4 * n + 6)) := by
    rw [show 4 * (n + j) + 6 = (4 * n + 6) + 4 * j by lib_nat]; exact SmallQ.pw_anti K O h1 Q hQ0 hQ1 _ _
  have s1 := O.mul_le_mul_right _ _ _ c1 (AreaLower.pw_nn K O Q hQ0 h1 (4 * (n + j) + 6))
  have s2 := O.mul_le_mul_right _ _ _ qm (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (n + j + 1)) (SU2CharExp.cN_nn K O h1 (2 * (n + 2))))
  have s3 := O.mul_le_mul_right _ _ _ H (SU2CharExp.cN_nn K O h1 (n + j + 1))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (TripleE.le_of_eq' K O _ _ ?_))))))
  all_goals lib_ring

/-- **tail of the heat list**: Σ_{k<r} H_{n+j+k} ≤ 2 H_{n+j} -/
theorem tailH (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQ1 : O.le Q K.one) (n : Nat) (H : CondH K O Q n) :
    ∀ r j, O.le (sumN K (fun k => ev K Q (eH (n + j + k))) r) (K.add (ev K Q (eH (n + j))) (ev K Q (eH (n + j))))
  | 0, j => by
    show O.le K.zero _
    have := O.add_le_add _ _ _ _ (ev_nn K O h1 Q hQ0 (eH (n + j))) (ev_nn K O h1 Q hQ0 (eH (n + j))); rw [K.zero_add] at this; exact this
  | r + 1, j => by
    rw [sumN_shift]
    have ih := tailH F h1 h10 Q hQ0 hQ1 n H r (j + 1)
    have rt := ratioH K O h1 Q hQ0 (n + j) (condH_up K O F h1 h10 Q hQ0 hQ1 n H j)
    rw [show n + (j + 1) = n + j + 1 by lib_nat] at ih
    rw [Nat.add_zero]
    have e : sumN K (fun k => ev K Q (eH (n + j + (k + 1)))) r = sumN K (fun k => ev K Q (eH (n + j + 1 + k))) r :=
      sumN_ext K _ _ (fun k => by rw [show n + j + (k + 1) = n + j + 1 + k by lib_nat]) r
    rw [e]
    exact O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ ih rt)

end SecondRing

#print axioms SecondRing.ev_eC
#print axioms SecondRing.cgc_mono_L
#print axioms SecondRing.tail_split
#print axioms SecondRing.ratioH
#print axioms SecondRing.tailH
