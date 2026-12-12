/-
  ym/HeatUpper — T45, G44a3c (upper bound for the heat bond-moving coefficients): for 0 ≤ Q ≤ 1 with 6Q¹⁰ ≤ 1,
  every truncation L and every n,
    C_n(L) ≤ (1 + 3Q⁶) Σ_{j<L} H_j H_{|n−j|}.
  (cg(j,k,n) = 0 for k < |n−j|; the inner sum is a tail of the heat list, HeatTail.tail.) Lean 4 core only, no axioms.
-/
import ym.HeatTail

namespace HeatUpper

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 CgSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cg_low : ∀ j k n, k + n < j → Fusion.cg j k n = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, 0, n, h => by
    show SU2Haar.dl (j + 1) n = 0
    exact SU2Char.dl_gt (j + 1) n (by rw [Nat.zero_add] at h; exact h)
  | j + 1, k + 1, n, h => by
    show Fusion.cg j k n + SU2Haar.dl (k + j + 2) n = 0
    have hkn : k + n < j := Nat.lt_of_succ_lt_succ (by show k + n + 1 < j + 1; rw [show k + n + 1 = k + 1 + n by lib_nat]; exact h)
    have hnj : n < j := Nat.lt_of_le_of_lt (Nat.le_add_left n k) hkn
    rw [cg_low j k n hkn, SU2Char.dl_gt (k + j + 2) n
      (Nat.lt_of_lt_of_le hnj (Nat.le_trans (Nat.le_add_left j k) (Nat.le_add_right (k + j) 2)))]

theorem dist_cases : ∀ j n, j + dist j n = n ∨ n + dist j n = j
  | 0, n => Or.inl (Nat.zero_add n)
  | j + 1, 0 => Or.inr (Nat.zero_add (j + 1))
  | j + 1, n + 1 => by
    show j + 1 + dist j n = n + 1 ∨ n + 1 + dist j n = j + 1
    cases dist_cases j n with
    | inl h => exact Or.inl (by rw [show j + 1 + dist j n = j + dist j n + 1 by lib_nat, h])
    | inr h => exact Or.inr (by rw [show n + 1 + dist j n = n + dist j n + 1 by lib_nat, h])

/-- cg(j,k,n) = 0 below the distance -/
theorem cg_below (j k n : Nat) (h : k < dist j n) : Fusion.cg j k n = 0 := by
  cases dist_cases j n with
  | inl e => exact Fusion.cg_top j k n (by rw [← e]; exact Nat.add_lt_add_left h j)
  | inr e => exact cg_low j k n (by rw [← e, Nat.add_comm n (dist j n)]; exact Nat.add_lt_add_right h n)

/-- a sum whose terms vanish below m is at most the shifted sum -/
theorem shift_le (F : Nat → R) (hF : ∀ k, O.le K.zero (F k)) : ∀ m, (∀ k, k < m → F k = K.zero) →
    ∀ L, O.le (sumN K F L) (sumN K (fun i => F (m + i)) L)
  | 0, _, L => by
    rw [SecondRing.sumN_ext_lt K (fun i => F (0 + i)) F L (fun i _ => by rw [Nat.zero_add])]; exact O.le_refl _
  | m + 1, hz, L => by
    cases L with
    | zero => exact O.le_refl _
    | succ L =>
      rw [sumN_shift, hz 0 (Nat.zero_lt_succ m)]
      have ih := shift_le (fun k => F (k + 1)) (fun k => hF _) m (fun k hk => hz (k + 1) (Nat.succ_lt_succ hk)) L
      rw [SecondRing.sumN_ext_lt K (fun i => F (m + i + 1)) (fun i => F (m + 1 + i)) L (fun i _ => by
        rw [show m + i + 1 = m + 1 + i by lib_nat])] at ih
      have g := sumN_succ_ge K O (fun i => F (m + 1 + i)) (fun i => hF _) L
      rw [show K.add K.zero (sumN K (fun k => F (k + 1)) L) = sumN K (fun k => F (k + 1)) L by lib_ring]
      exact O.le_trans _ _ _ ih g

theorem tl_eq (Q : R) : ∀ d m, HeatTail.tl K Q m d = sumN K (fun i => hH K Q (m + i)) d
  | 0, _ => rfl
  | d + 1, m => by
    show K.add (hH K Q m) (HeatTail.tl K Q (m + 1) d) = _
    rw [tl_eq Q d (m + 1), sumN_shift, Nat.add_zero]
    congr 1
    exact SecondRing.sumN_ext_lt K _ _ d (fun i _ => by rw [show m + 1 + i = m + (i + 1) by lib_nat])

/-- inner sum: Σ_{k<L} cg(j,k,n) H_k ≤ (1 + 3Q⁶) H_{|n−j|} -/
theorem inner (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one) (j n L : Nat) :
    O.le (sumN K (fun k => K.mul (cN K (Fusion.cg j k n)) (hH K Q k)) L)
      (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (hH K Q (dist j n))) := by
  have hHn := hH_nn K O h1 Q hQ0
  have Fn : ∀ k, O.le K.zero (K.mul (cN K (Fusion.cg j k n)) (hH K Q k)) :=
    fun k => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (hHn k)
  have s1 := shift_le K O _ Fn (dist j n) (fun k hk => by rw [cg_below j k n hk]; unfold cN; lib_ring) L
  have s2 : O.le (sumN K (fun i => K.mul (cN K (Fusion.cg j (dist j n + i) n)) (hH K Q (dist j n + i))) L)
      (sumN K (fun i => hH K Q (dist j n + i)) L) := by
    apply SecondRingC1.sumN_mono K O; intro i
    have := O.mul_le_mul_right _ _ (hH K Q (dist j n + i)) (SecondRing.cg_one K O h1 j (dist j n + i) n) (hHn _)
    rw [K.one_mul] at this; exact this
  have s3 := HeatTail.tail K O h1 Q hQ0 hQ1 h6 L (dist j n)
  rw [tl_eq] at s3
  have p := SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 (4 * dist j n)
  rw [show 6 + 4 * dist j n = 4 * dist j n + 6 by lib_nat] at p
  have f : O.le (K.add K.one (K.mul (cN K 3) (pwR K Q (4 * dist j n + 6)))) (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) :=
    O.add_le_add _ _ _ _ (O.le_refl _) (by
      have := O.mul_le_mul_right _ _ (cN K 3) p (SU2CharExp.cN_nn K O h1 3)
      rw [K.mul_comm, K.mul_comm (pwR K Q 6)] at this; exact this)
  have s4 := O.mul_le_mul_right _ _ (hH K Q (dist j n)) f (hHn _)
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 (O.le_trans _ _ _ s3 s4))

/-- **G44a3c**: C_n(L) ≤ (1 + 3Q⁶) Σ_{j<L} H_j H_{|n−j|} -/
theorem C_upper (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h6 : O.le (K.mul (cN K 6) (pwR K Q 10)) K.one) (L n : Nat) :
    O.le (C K (hH K Q) L n)
      (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (sumN K (fun j => K.mul (hH K Q j) (hH K Q (dist j n))) L)) := by
  have hHn := hH_nn K O h1 Q hQ0
  unfold C
  rw [← sumN_mul]
  apply SecondRingC1.sumN_mono K O; intro j
  rw [SecondRing.sumN_ext_lt K _ (fun k => K.mul (hH K Q j) (K.mul (cN K (Fusion.cg j k n)) (hH K Q k))) L
    (fun k _ => by lib_ring), sumN_mul]
  have := O.mul_le_mul_right _ _ (hH K Q j) (inner K O h1 Q hQ0 hQ1 h6 j n L) (hHn j)
  rw [K.mul_comm (sumN K _ L), show K.mul (K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (hH K Q (dist j n))) (hH K Q j)
    = K.mul (K.add K.one (K.mul (cN K 3) (pwR K Q 6))) (K.mul (hH K Q j) (hH K Q (dist j n))) by lib_ring] at this
  exact this

/-- S_s(L) = Σ_{j,k<L, j+k=s} H_j H_k -/
def S (H : Nat → R) (L s : Nat) : R :=
  sumN K (fun j => sumN K (fun k => K.mul (cN K (SU2Haar.dl (j + k) s)) (K.mul (H j) (H k))) L) L

theorem dl_le_cg (j k s : Nat) : SU2Haar.dl (j + k) s ≤ Fusion.cg j k s := by
  cases Nat.decEq (j + k) s with
  | isTrue h => subst h; rw [SU2Char.dl_self, HeatLower.cg_top1]; exact Nat.le_refl 1
  | isFalse h => rw [Fusion.dl_ne (j + k) s h]; exact Nat.zero_le _

/-- **lower bound**: S_s(L) ≤ C_s(L) for any nonnegative list -/
theorem S_le_C (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (L s : Nat) :
    O.le (S K H L s) (C K H L s) := by
  unfold S C
  apply SecondRingC1.sumN_mono K O; intro j
  apply SecondRingC1.sumN_mono K O; intro k
  exact O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (dl_le_cg j k s)) (O.mul_nonneg _ _ (hH j) (hH k))

end HeatUpper

#print axioms HeatUpper.cg_low
#print axioms HeatUpper.dist_cases
#print axioms HeatUpper.cg_below
#print axioms HeatUpper.shift_le
#print axioms HeatUpper.tl_eq
#print axioms HeatUpper.inner
#print axioms HeatUpper.C_upper
#print axioms HeatUpper.dl_le_cg
#print axioms HeatUpper.S_le_C
