/-
  ym/DiagAsmO — T45, G78m 6f-A′-2f, odd n = 2p + 1: the box steps change sign once, so the odd box difference is
  ≥ 0 at every L as soon as it is ≥ 0 for all large L (0 < Q, 20Q ≤ 19).
    boxO_zero   BoxO p L = 0 for L ≤ p + 1
    ewo0_nn     the first step is ≥ 0: (2p+2)FF(p+2) ≤ Modd p·FF(p+1)
    trich, split2   order case splits on Nat (structural)
    boxO_pers   step k ≤ 0 ⇒ step (k+1) ≤ 0 for T k = BoxO p (p + 2 + k)
                (DiagSwOE.swo_pers inside the switching range, tr_pers at L = 2p+2, DiagOddBox.od_step after)
    boxO_nn     (∀ d, 0 ≤ BoxO p (J + d)) ⇒ ∀ L, 0 ≤ BoxO p L
  Lean 4 core only, no axioms.
-/
import ym.DiagSwOE

namespace DiagAsmO

open YMChain LinkIntegral SU2Char HeatR HeatCg DiagStep DiagSum DiagOdd DiagOddBox DiagSwOE

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem mulS_zero (D : Nat) : mulS K D K.zero = K.zero := by
  cases D with
  | zero => rfl
  | succ D => show K.add K.zero K.zero = K.zero; lib_ring

theorem sumN_zero (f : Nat → R) (hf : ∀ c, f c = K.zero) : ∀ n, QBinom.sumN K f n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (QBinom.sumN K f n) (f n) = K.zero
    rw [sumN_zero f hf n, hf n]; lib_ring

theorem boxO_zero (Q : R) (p L : Nat) (h : L ≤ p + 1) : BoxO K Q p L = K.zero := by
  have hp : ∀ c, posO K Q p L c = K.zero := fun c => by
    unfold posO
    rw [LibNatSub.sub_eq_zero (Nat.le_trans h (show p + 1 ≤ p + c + 1 by lib_nat_le))]
    exact mulS_zero K (2 * c + 1)
  have hn : ∀ c, negO K Q p L c = K.zero := fun c => by
    unfold negO
    rw [LibNatSub.sub_eq_zero (Nat.le_trans h (show p + 1 ≤ p + 1 + c by lib_nat_le))]
    exact mulS_zero K (2 * c)
  unfold BoxO
  rw [sumN_zero K _ hp, sumN_zero K _ hn]
  generalize cN K (2 * p + 3) = a; generalize pwR K Q (4 * p + 5) = u; generalize cN K (2 * p + 2) = b
  lib_ring

theorem ewo0_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (z : Nat) :
    O.le K.zero (EWo K Q z 0) := by
  show O.le K.zero (K.add (K.neg (K.mul (cN K (2 * z + 2)) (FF K Q (z + 2))))
    (K.add K.zero (K.mul (Modd K Q z) (FF K Q (z + 1)))))
  have cn := fun k => SU2CharExp.cN_nn K O h1 k
  have pw := fun k => AreaLower.pw_nn K O Q hQ0 h1 k
  have C0 : O.le K.zero (K.mul (K.mul (K.mul (cN K 2) (cN K 2)) (cN K (z + 1)))
      (K.mul (pwR K Q (2 * (z + 1) * (z + 1))) (pwR K Q (4 * z + 5)))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (cn 2) (cn 2)) (cn _)) (O.mul_nonneg _ _ (pw _) (pw _))
  have a1 : O.le (K.mul (cN K (z + 2)) (pwR K Q 1)) (cN K (z + 2)) :=
    O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (cn _) (Tail.pw_le_one K O h1 Q hQ0 hQ1 1))
      (N0Close.le_eq K O _ _ (by generalize cN K (z + 2) = x; lib_ring))
  have a2 := O.le_trans _ _ _ a1 (SU2CharExp.cN_mono K O h1 (z + 2) (2 * z + 3) (by lib_nat_le))
  have a3 := N0CellC.mul_le_l K O _ _ _ C0 a2
  refine O.le_trans _ _ _ (AltSum.le_sub K O _ _ a3) (N0Close.le_eq K O _ _ ?_)
  unfold Modd FF
  rw [cN_split K 2 (z + 1) (2 * z + 2) (by lib_nat), cN_split K 2 (z + 2) (2 * (z + 2)) rfl,
    cN_split K 2 (z + 1) (2 * (z + 1)) rfl,
    pw_split K Q (2 * (z + 1) * (z + 1) + (4 * z + 5)) 1 (2 * (z + 2) * (z + 2)) (by lib_nat),
    pw_split K Q (2 * (z + 1) * (z + 1)) (4 * z + 5) (2 * (z + 1) * (z + 1) + (4 * z + 5)) rfl]
  generalize cN K 2 = t; generalize cN K (z + 1) = a; generalize cN K (z + 2) = b; generalize cN K (2 * z + 3) = c
  generalize pwR K Q (2 * (z + 1) * (z + 1)) = P; generalize pwR K Q (4 * z + 5) = U; generalize pwR K Q 1 = W
  lib_ring

theorem trich : ∀ (p k : Nat), (∃ a, k + 2 + a = p) ∨ k + 1 = p ∨ (∃ i, k = p + i)
  | 0, k => Or.inr (Or.inr ⟨k, by lib_nat⟩)
  | p + 1, 0 => by
    cases p with
    | zero => exact Or.inr (Or.inl rfl)
    | succ p => exact Or.inl ⟨p, by lib_nat⟩
  | p + 1, k + 1 => by
    cases trich p k with
    | inl h => obtain ⟨a, ha⟩ := h; exact Or.inl ⟨a, by rw [← ha]; lib_nat⟩
    | inr h =>
      cases h with
      | inl h => exact Or.inr (Or.inl (by rw [← h]))
      | inr h => obtain ⟨i, hi⟩ := h; exact Or.inr (Or.inr ⟨i, by rw [hi]; lib_nat⟩)

theorem split2 : ∀ (p L : Nat), L ≤ p + 1 ∨ ∃ k, L = p + 2 + k
  | _, 0 => Or.inl (Nat.zero_le _)
  | 0, L + 1 => by
    cases L with
    | zero => exact Or.inl (Nat.le_refl 1)
    | succ L => exact Or.inr ⟨L, by lib_nat⟩
  | p + 1, L + 1 => by
    cases split2 p L with
    | inl h => exact Or.inl (Nat.succ_le_succ h)
    | inr h => obtain ⟨k, hk⟩ := h; exact Or.inr ⟨k, by rw [hk]; lib_nat⟩

theorem step_eq (T : Nat → R) (k : Nat) (F X : R) (hT : T (k + 1) = K.add (T k) (K.mul F X)) :
    Unimodal.step K T k = K.mul F X := by
  unfold Unimodal.step; rw [hT]; generalize T k = y; generalize K.mul F X = w; lib_ring

theorem neg_of (F X : R) (hF0 : O.le K.zero F) (hF : F ≠ K.zero) (h : O.le (K.mul F X) K.zero) : O.le X K.zero := by
  apply O.pos_cancel _ _ F hF0 hF
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
  · lib_ring
  · lib_ring

theorem of_neg (F X : R) (hF0 : O.le K.zero F) (h : O.le X K.zero) : O.le (K.mul F X) K.zero :=
  O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ hF0 h) (N0Close.le_eq K O _ _ (by lib_ring))

/-- the box step at T k = BoxO p (p + 2 + k), inside the switching range -/
theorem incA (Q : R) (a k : Nat) :
    BoxO K Q (a + (k + 1)) (a + (k + 1) + 2 + k + 1)
      = K.add (BoxO K Q (a + (k + 1)) (a + (k + 1) + 2 + k))
          (K.mul (FF K Q (a + 2 * (k + 1) + 1 + 1)) (EWo K Q a (k + 1))) := by
  rw [show a + (k + 1) + 2 + k + 1 = a + 2 * (k + 1) + 1 + 1 by lib_nat,
    show a + (k + 1) + 2 + k = a + 2 * (k + 1) + 1 by lib_nat]
  exact swo_step K Q a (k + 1)

/-- the box step at T k = BoxO p (p + 2 + k), k = p + i (full range) -/
theorem incB (Q : R) (p i : Nat) :
    BoxO K Q p (p + 2 + (p + i) + 1)
      = K.add (BoxO K Q p (p + 2 + (p + i))) (K.mul (FF K Q (2 * (p + 1) + i + 1)) (OD K Q p i)) := by
  rw [show p + 2 + (p + i) + 1 = 2 * (p + 1) + i + 1 by lib_nat, show p + 2 + (p + i) = 2 * (p + 1) + i by lib_nat]
  exact box_stepO K Q p i

theorem boxO_pers (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p k : Nat)
    (h : O.le (Unimodal.step K (fun k => BoxO K Q p (p + 2 + k)) k) K.zero) :
    O.le (Unimodal.step K (fun k => BoxO K Q p (p + 2 + k)) (k + 1)) K.zero := by
  have ffn := fun n => ff_nn K O h1 Q hQ0 n
  have ffne := fun n => ff_ne K O h1 h10 Q hQ0 hQne n
  cases trich p k with
  | inl hc =>
    obtain ⟨a, ha⟩ := hc
    subst ha
    have e0 := incA K Q (a + 1) k
    have e1 := incA K Q a (k + 1)
    rw [show a + 1 + (k + 1) = k + 2 + a by lib_nat] at e0
    rw [show a + (k + 1 + 1) = k + 2 + a by lib_nat] at e1
    have s0 := step_eq K (fun j => BoxO K Q (k + 2 + a) (k + 2 + a + 2 + j)) k _ _ e0
    rw [s0] at h
    have x := neg_of K O _ _ (ffn _) (ffne _) h
    have y := swo_pers K O h1 h10 Q hQ0 hQne hQ1 h19 a (k + 1) (by lib_nat_le) x
    have s1 := step_eq K (fun j => BoxO K Q (k + 2 + a) (k + 2 + a + 2 + j)) (k + 1) _ _ e1
    rw [s1]
    exact of_neg K O _ _ (ffn _) y
  | inr hc =>
    cases hc with
    | inl hc =>
      subst hc
      have e0 := incA K Q 0 k
      rw [show 0 + (k + 1) = k + 1 by lib_nat] at e0
      have e1 := incB K Q (k + 1) 0
      rw [show k + 1 + 0 = k + 1 by lib_nat] at e1
      have s0 := step_eq K (fun j => BoxO K Q (k + 1) (k + 1 + 2 + j)) k _ _ e0
      rw [s0] at h
      have x := neg_of K O _ _ (ffn _) (ffne _) h
      have y := tr_pers K O h1 h10 Q hQ0 hQne hQ1 h19 k x
      have s1 := step_eq K (fun j => BoxO K Q (k + 1) (k + 1 + 2 + j)) (k + 1) _ _ e1
      rw [s1]
      exact of_neg K O _ _ (ffn _) y
    | inr hc =>
      obtain ⟨i, hi⟩ := hc
      subst hi
      have e0 := incB K Q p i
      have e1 := incB K Q p (i + 1)
      rw [show p + (i + 1) = p + i + 1 by lib_nat] at e1
      have s0 := step_eq K (fun j => BoxO K Q p (p + 2 + j)) (p + i) _ _ e0
      rw [s0] at h
      have x := neg_of K O _ _ (ffn _) (ffne _) h
      have y := od_step K O h1 h10 Q hQ0 hQne hQ1 h19 p i x
      have s1 := step_eq K (fun j => BoxO K Q p (p + 2 + j)) (p + i + 1) _ _ e1
      rw [s1]
      exact of_neg K O _ _ (ffn _) y

theorem boxO_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (hQ1 : O.le Q K.one) (h19 : O.le (K.mul (cN K 20) Q) (cN K 19)) (p J : Nat)
    (hJ : ∀ d, O.le K.zero (BoxO K Q p (J + d))) : ∀ L, O.le K.zero (BoxO K Q p L) := by
  have T0 : O.le K.zero (BoxO K Q p (p + 2 + 0)) := by
    have e : BoxO K Q p (p + 2 + 0) = K.add (BoxO K Q p (p + 1)) (K.mul (FF K Q (p + 2)) (EWo K Q p 0)) :=
      swo_step K Q p 0
    rw [e, boxO_zero K Q p (p + 1) (Nat.le_refl _)]
    exact O.le_trans _ _ _ (O.mul_nonneg _ _ (ff_nn K O h1 Q hQ0 _) (ewo0_nn K O h1 Q hQ0 hQ1 p))
      (N0Close.le_eq K O _ _ (by generalize K.mul (FF K Q (p + 2)) (EWo K Q p 0) = w; lib_ring))
  have all := Unimodal.nn_all K O (fun k => BoxO K Q p (p + 2 + k)) T0
    (fun k h => boxO_pers K O h1 h10 Q hQ0 hQne hQ1 h19 p k h) J (fun d => by
      show O.le K.zero (BoxO K Q p (p + 2 + (J + d)))
      rw [show p + 2 + (J + d) = J + (p + 2 + d) by lib_nat]; exact hJ _)
  intro L
  cases split2 p L with
  | inl h => rw [boxO_zero K Q p L h]; exact O.le_refl _
  | inr h => obtain ⟨k, hk⟩ := h; rw [hk]; exact all k

end DiagAsmO

#print axioms DiagAsmO.mulS_zero
#print axioms DiagAsmO.sumN_zero
#print axioms DiagAsmO.boxO_zero
#print axioms DiagAsmO.ewo0_nn
#print axioms DiagAsmO.trich
#print axioms DiagAsmO.split2
#print axioms DiagAsmO.step_eq
#print axioms DiagAsmO.neg_of
#print axioms DiagAsmO.of_neg
#print axioms DiagAsmO.incA
#print axioms DiagAsmO.incB
#print axioms DiagAsmO.boxO_pers
#print axioms DiagAsmO.boxO_nn
