/-
  ym/HeatWin — T45, G78m route (f), part 6d(a): the heat-product formula on one diagonal D.
    n = D + 2e + 1 (wrong parity):  lp n (2i + D) = 0 for all i
    n = D + 2e:   Σ_{i<e+k} lp n (2i + D) · w(i) = Σ_{t<k} w(e + t)
  so  4q² c_n = Σ_{e ≤ n/2} μ_{n−2e} Σ_t (M² − (n−2e)²) Q^{M²+(n−2e)²},  M = n + 2 + 2t  (outer Gaussian tail in M).
  Lean 4 core only, no axioms.
-/
import ym.HeatCg
import ym.ThetaDup4

namespace HeatWin

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit HeatCg CgCorr

variable {R : Type} (K : DetChain.CRing R)

theorem lp_odd (D e i : Nat) : lp (D + 2 * e + 1) (i + (i + D)) = 0 := by
  cases Nat.lt_or_ge i (e + 1) with
  | inl h =>
    apply lp_lt
    have h2 : i + (i + D) + 1 ≤ D + 2 * e + 1 := by
      have hi : i ≤ e := Nat.le_of_lt_succ h
      have : i + (i + D) ≤ e + (e + D) := Nat.add_le_add hi (Nat.add_le_add_right hi D)
      rw [show D + 2 * e + 1 = e + (e + D) + 1 by lib_nat]
      exact Nat.succ_le_succ this
    exact h2
  | inr h =>
    match LibNatSub.le_ex h with
    | ⟨u, hu⟩ =>
      rw [hu, show e + 1 + u + (e + 1 + u + D) = (D + 2 * e + 1) + (2 * u + 1) by lib_nat, lp_shift, ev_add2]
      rfl

theorem lp_even_lo (D e i : Nat) (h : i < e) : lp (D + 2 * e) (i + (i + D)) = 0 := by
  apply lp_lt
  have h1 : i + 1 + (i + 1 + D) ≤ e + (e + D) := Nat.add_le_add h (Nat.add_le_add_right h D)
  rw [show i + 1 + (i + 1 + D) = (i + (i + D)) + 1 + 1 by lib_nat, show e + (e + D) = D + 2 * e by lib_nat] at h1
  exact Nat.le_of_succ_le h1

theorem lp_even_hi (D e t : Nat) : lp (D + 2 * e) (e + t + (e + t + D)) = 1 := by
  rw [show e + t + (e + t + D) = (D + 2 * e) + (2 * t + 0) by lib_nat, lp_shift, ev_add2]
  rfl

/-- **wrong parity**: the diagonal contributes nothing -/
theorem win_odd (D e m : Nat) (w : Nat → R) :
    QBinom.sumN K (fun i => K.mul (cN K (lp (D + 2 * e + 1) (i + (i + D)))) (w i)) m = K.zero := by
  rw [sumN_zero_fn K _ (fun i => by rw [lp_odd]; show K.mul K.zero (w i) = K.zero; lib_ring)]

/-- **right parity**: the diagonal is the tail of w from e -/
theorem win_even (D e k : Nat) (w : Nat → R) :
    QBinom.sumN K (fun i => K.mul (cN K (lp (D + 2 * e) (i + (i + D)))) (w i)) (e + k)
      = QBinom.sumN K (fun t => w (e + t)) k := by
  rw [ThetaDup4.sumN_split]
  have z : QBinom.sumN K (fun i => K.mul (cN K (lp (D + 2 * e) (i + (i + D)))) (w i)) e = K.zero := by
    rw [ThetaDup3.sumN_ext_lt K (fun i => K.mul (cN K (lp (D + 2 * e) (i + (i + D)))) (w i)) (fun _ => K.zero) e
      (fun i hi => by rw [lp_even_lo D e i hi]; show K.mul K.zero (w i) = K.zero; lib_ring), sumN_zero]
  rw [z, QBinom.sumN_ext K (fun t => K.mul (cN K (lp (D + 2 * e) (e + t + (e + t + D)))) (w (e + t)))
    (fun t => w (e + t)) (fun t => by rw [lp_even_hi, SU2CharExp.cN_one]; lib_ring) k]
  lib_ring

end HeatWin

#print axioms HeatWin.lp_odd
#print axioms HeatWin.lp_even_lo
#print axioms HeatWin.lp_even_hi
#print axioms HeatWin.win_odd
#print axioms HeatWin.win_even
