/-
  ym/DiagRho — T45, G56e-4b: sign persistence of the box-step diagonal sum from the A,B-free ratio criterion.
  With DS q j = A·Y(j) − B·E(j) (DiagWin.ds_win), E(j) = Σ_{e≤p} FF(2e+j) > 0 and Y(j) = 2E(j+1) − FF(2p+j+1):
    stay_step   Y(j+1)E(j) ≤ Y(j)E(j+1)  and  DS(j) ≤ 0   ⇒   DS(j+1) ≤ 0          (every Q > 0)
    stay_all    ρ = Y/E nonincreasing from j₀ on and DS(j₀) ≤ 0 ⇒ DS(j₀ + m) ≤ 0 for every m
  Neither A, B nor any numeric bound on Q enters; the ratio criterion is what remains to be shown as Q → 1.
  Lean 4 core only, no axioms.
-/
import ym.DiagWin
import ym.HeatGoodL

namespace DiagRho

open YMChain LinkIntegral SU2Char DiagStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Yw (Q : R) (q j : Nat) : R :=
  K.add (K.mul (cN K 2) (DiagWin.Ew K Q (j + 1) (q + 2))) (K.neg (FF K Q (2 * (q + 1) + (j + 1))))

theorem ds_eq (Q : R) (q j : Nat) :
    DiagSum.DS K Q q j = K.add (K.mul (DiagSum.Ap K Q (q + 1)) (Yw K Q q j)) (K.neg (K.mul (Bp K (q + 1)) (DiagWin.Ew K Q j (q + 2)))) :=
  DiagWin.ds_win K Q q j

theorem add_ne (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (hbne : b ≠ K.zero) : K.add a b ≠ K.zero := by
  intro e
  apply hbne
  have s := O.add_le_add _ _ _ _ ha (O.le_refl b)
  rw [e, show K.add K.zero b = b by lib_ring] at s
  exact O.le_antisymm _ _ s hb

theorem ew_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (j : Nat) :
    ∀ n, O.le K.zero (DiagWin.Ew K Q j n)
  | 0 => O.le_refl _
  | n + 1 => HeatGoodL.add_nn K O _ _ (ew_nn h1 Q hQ0 j n) (DiagStep.ff_nn K O h1 Q hQ0 _)

theorem ew_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (j n : Nat) : DiagWin.Ew K Q (j + 1) (n + 1) ≠ K.zero := by
  show K.add (DiagWin.Ew K Q (j + 1) n) (FF K Q (2 * n + (j + 1))) ≠ K.zero
  exact add_ne K O _ _ (ew_nn K O h1 Q hQ0 _ n) (DiagStep.ff_nn K O h1 Q hQ0 _)
    (DiagSum.ff_ne K O h1 h10 Q hQ0 hQne (2 * n + j))

/-- abstract step: E₀ > 0, E₁ ≥ 0, A ≥ 0, Y₁E₀ ≤ Y₀E₁, A·Y₀ − B·E₀ ≤ 0 ⇒ A·Y₁ − B·E₁ ≤ 0 -/
theorem step_abs (A B Y0 Y1 E0 E1 : R) (hA : O.le K.zero A) (hE0 : O.le K.zero E0) (hE0ne : E0 ≠ K.zero)
    (hE1 : O.le K.zero E1) (hr : O.le (K.mul Y1 E0) (K.mul Y0 E1))
    (h : O.le (K.add (K.mul A Y0) (K.neg (K.mul B E0))) K.zero) :
    O.le (K.add (K.mul A Y1) (K.neg (K.mul B E1))) K.zero := by
  apply O.pos_cancel _ _ E0 hE0 hE0ne
  have a := N0CellC.mul_le_l K O _ _ A hA hr
  have b := O.mul_le_mul_right _ _ E1 h hE1
  have s := O.add_le_add _ _ _ _ a (O.le_refl (K.neg (K.mul (K.mul B E1) E0)))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

/-- **one step of sign persistence** -/
theorem stay_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (q j : Nat)
    (hr : O.le (K.mul (Yw K Q q (j + 2)) (DiagWin.Ew K Q (j + 1) (q + 2)))
      (K.mul (Yw K Q q (j + 1)) (DiagWin.Ew K Q (j + 2) (q + 2))))
    (h : O.le (DiagSum.DS K Q q (j + 1)) K.zero) : O.le (DiagSum.DS K Q q (j + 2)) K.zero := by
  rw [ds_eq] at h ⊢
  exact step_abs K O _ _ _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
    (ew_nn K O h1 Q hQ0 _ _) (ew_ne K O h1 h10 Q hQ0 hQne j (q + 1)) (ew_nn K O h1 Q hQ0 _ _) hr h

/-- **sign persistence from the ratio criterion** -/
theorem stay_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (q j : Nat)
    (hr : ∀ m, O.le (K.mul (Yw K Q q (j + m + 2)) (DiagWin.Ew K Q (j + m + 1) (q + 2)))
      (K.mul (Yw K Q q (j + m + 1)) (DiagWin.Ew K Q (j + m + 2) (q + 2))))
    (h : O.le (DiagSum.DS K Q q (j + 1)) K.zero) : ∀ m, O.le (DiagSum.DS K Q q (j + m + 1)) K.zero
  | 0 => h
  | m + 1 => stay_step K O h1 h10 Q hQ0 hQne q (j + m) (hr m) (stay_all h1 h10 Q hQ0 hQne q j hr h m)

end DiagRho

#print axioms DiagRho.ds_eq
#print axioms DiagRho.add_ne
#print axioms DiagRho.ew_nn
#print axioms DiagRho.ew_ne
#print axioms DiagRho.step_abs
#print axioms DiagRho.stay_step
#print axioms DiagRho.stay_all
