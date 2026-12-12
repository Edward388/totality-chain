/-
  ym/DiagAsmE — T45, G78m 6f-A′-2f, even n = 2p (p = q + 1): the box steps change sign once, so the even box
  difference is ≥ 0 at every L as soon as it is ≥ 0 for all large L (0 < Q, 20Q ≤ 19).
    boxE_zero   BoxE q L = 0 for L ≤ q + 1
    boxE_first  BoxE q (q + 2) ≥ 0 (only positive diagonals are present)
    full_dn     every step from L = 2p + 1 on is ≤ 0 (DiagBase.ds_all)
    boxE_pers   step k ≤ 0 ⇒ step (k+1) ≤ 0 for T k = BoxE q (q + 2 + k) (DiagSwE.sw_pers in the switching range)
    boxE_nn     (∀ d, 0 ≤ BoxE q (J + d)) ⇒ ∀ L, 0 ≤ BoxE q L
  Lean 4 core only, no axioms.
-/
import ym.DiagSwE
import ym.DiagAsmO

namespace DiagAsmE

open YMChain LinkIntegral SU2Char HeatR HeatCg DiagStep DiagSum DiagBox DiagSwE DiagAsmO

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem boxE_zero (Q : R) (q L : Nat) (h : L ≤ q + 1) : BoxE K Q q L = K.zero := by
  have hp : ∀ c, posD K Q q L c = K.zero := fun c => by
    unfold posD
    rw [LibNatSub.sub_eq_zero (Nat.le_trans h (show q + 1 ≤ q + 1 + c by lib_nat_le))]
    exact mulS_zero K (2 * c)
  have hn : ∀ c, negD K Q q L c = K.zero := fun c => by
    unfold negD
    rw [LibNatSub.sub_eq_zero (Nat.le_trans h (show q + 1 ≤ q + 1 + c + 1 by lib_nat_le))]
    exact mulS_zero K (2 * c + 1)
  unfold BoxE
  rw [sumN_zero K _ hp, sumN_zero K _ hn]
  generalize cN K (2 * (q + 1) + 2) = a; generalize pwR K Q (4 * (q + 1) + 3) = u
  generalize cN K (2 * (q + 1) + 1) = b
  lib_ring

theorem mulS_nn (D : Nat) (S : R) (h : O.le K.zero S) : O.le K.zero (mulS K D S) := by
  cases D with
  | zero => exact h
  | succ D => exact DiagBase.nn_add K O _ _ h h

theorem sum_nn (f : Nat → R) : ∀ n, (∀ c, c < n → O.le K.zero (f c)) → O.le K.zero (QBinom.sumN K f n)
  | 0, _ => O.le_refl _
  | n + 1, h => DiagBase.nn_add K O _ _ (sum_nn f n (fun c hc => h c (Nat.le.step hc))) (h n (Nat.le_refl _))

theorem boxE_first (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (q : Nat) :
    O.le K.zero (BoxE K Q q (q + 2)) := by
  have hn : ∀ c, negD K Q q (q + 2) c = K.zero := fun c => by
    unfold negD
    rw [LibNatSub.sub_eq_zero (show q + 2 ≤ q + 1 + c + 1 by lib_nat_le)]
    exact mulS_zero K (2 * c + 1)
  have S0 : O.le K.zero (QBinom.sumN K (posD K Q q (q + 2)) (q + 1 + 1)) :=
    sum_nn K O _ _ (fun c hc => by
      unfold posD
      apply mulS_nn K O
      apply sum_nn K O
      intro t _
      apply HeatLRPair.wgt_nn K O h1 Q hQ0
      obtain ⟨r, hr⟩ := Nat.le.dest (Nat.le_of_lt_succ hc)
      rw [← hr]; lib_nat_le)
  unfold BoxE
  rw [sumN_zero K _ hn]
  have P := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (2 * (q + 1) + 2))
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 (4 * (q + 1) + 3)) S0)
  refine O.le_trans _ _ _ P (N0Close.le_eq K O _ _ ?_)
  generalize K.mul (cN K (2 * (q + 1) + 2)) (K.mul (pwR K Q (4 * (q + 1) + 3))
    (QBinom.sumN K (posD K Q q (q + 2)) (q + 1 + 1))) = w
  generalize cN K (2 * (q + 1) + 1) = b
  lib_ring

/-- the box step at T k = BoxE q (q + 2 + k) inside the switching range (q = z + m, k = m) -/
theorem incAE (Q : R) (z m : Nat) :
    BoxE K Q (z + m) (z + m + 2 + m + 1)
      = K.add (BoxE K Q (z + m) (z + m + 2 + m)) (K.mul (FF K Q (z + 2 * m + 2 + 1)) (EWz K Q z m)) := by
  rw [show z + m + 2 + m + 1 = z + 2 * m + 2 + 1 by lib_nat, show z + m + 2 + m = z + 2 * m + 2 by lib_nat]
  exact sw_step K Q z m

/-- the box step at T k = BoxE q (q + 2 + k), k = q + 1 + i (all diagonals present) -/
theorem incBE (Q : R) (q i : Nat) :
    BoxE K Q q (q + 2 + (q + 1 + i) + 1)
      = K.add (BoxE K Q q (q + 2 + (q + 1 + i))) (K.mul (FF K Q (2 * (q + 1) + 1 + i + 1)) (DS K Q q (i + 1))) := by
  rw [show q + 2 + (q + 1 + i) + 1 = 2 * (q + 1) + 1 + i + 1 by lib_nat,
    show q + 2 + (q + 1 + i) = 2 * (q + 1) + 1 + i by lib_nat]
  exact box_step K Q q i

theorem full_dn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q i : Nat) :
    O.le (Unimodal.step K (fun j => BoxE K Q q (q + 2 + j)) (q + 1 + i)) K.zero := by
  have s := step_eq K (fun j => BoxE K Q q (q + 2 + j)) (q + 1 + i) _ _ (incBE K Q q i)
  rw [s]
  have d := DiagBase.ds_all K O h1 h10 Q hQ0 hQne hQ1 h19 q i
  rw [show 0 + 1 + i = i + 1 by lib_nat] at d
  exact of_neg K O _ _ (ff_nn K O h1 Q hQ0 _) d

theorem boxE_pers (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q k : Nat)
    (h : O.le (Unimodal.step K (fun k => BoxE K Q q (q + 2 + k)) k) K.zero) :
    O.le (Unimodal.step K (fun k => BoxE K Q q (q + 2 + k)) (k + 1)) K.zero := by
  cases trich (q + 1) k with
  | inl hc =>
    obtain ⟨a, ha⟩ := hc
    have hq : q = k + 1 + a := Nat.succ.inj (show q + 1 = k + 1 + a + 1 by rw [← ha]; lib_nat)
    subst hq
    have e0 := incAE K Q (a + 1) k
    have e1 := incAE K Q a (k + 1)
    rw [show a + 1 + k = k + 1 + a by lib_nat] at e0
    rw [show a + (k + 1) = k + 1 + a by lib_nat] at e1
    have s0 := step_eq K (fun j => BoxE K Q (k + 1 + a) (k + 1 + a + 2 + j)) k _ _ e0
    rw [s0] at h
    have x := neg_of K O _ _ (ff_nn K O h1 Q hQ0 _) (ff_ne K O h1 h10 Q hQ0 hQne _) h
    have y := sw_pers K O h1 h10 Q hQ0 hQne hQ1 h19 a k x
    have s1 := step_eq K (fun j => BoxE K Q (k + 1 + a) (k + 1 + a + 2 + j)) (k + 1) _ _ e1
    rw [s1]
    exact of_neg K O _ _ (ff_nn K O h1 Q hQ0 _) y
  | inr hc =>
    cases hc with
    | inl hc =>
      have hk : k = q := Nat.succ.inj hc
      rw [hk]
      exact full_dn K O h1 h10 Q hQ0 hQne hQ1 h19 q 0
    | inr hc =>
      obtain ⟨i, hi⟩ := hc
      rw [hi]
      exact full_dn K O h1 h10 Q hQ0 hQne hQ1 h19 q (i + 1)

theorem boxE_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (q J : Nat)
    (hJ : ∀ d, O.le K.zero (BoxE K Q q (J + d))) : ∀ L, O.le K.zero (BoxE K Q q L) := by
  have all := Unimodal.nn_all K O (fun k => BoxE K Q q (q + 2 + k)) (boxE_first K O h1 Q hQ0 q)
    (fun k h => boxE_pers K O h1 h10 Q hQ0 hQne hQ1 h19 q k h) J (fun d => by
      show O.le K.zero (BoxE K Q q (q + 2 + (J + d)))
      rw [show q + 2 + (J + d) = J + (q + 2 + d) by lib_nat]; exact hJ _)
  intro L
  cases split2 q L with
  | inl h => rw [boxE_zero K Q q L h]; exact O.le_refl _
  | inr h => obtain ⟨k, hk⟩ := h; rw [hk]; exact all k

end DiagAsmE

#print axioms DiagAsmE.boxE_zero
#print axioms DiagAsmE.mulS_nn
#print axioms DiagAsmE.sum_nn
#print axioms DiagAsmE.boxE_first
#print axioms DiagAsmE.incAE
#print axioms DiagAsmE.incBE
#print axioms DiagAsmE.full_dn
#print axioms DiagAsmE.boxE_pers
#print axioms DiagAsmE.boxE_nn
