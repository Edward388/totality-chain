/-
  ym/HeatAsm — T45, G78m route (f), part 6d(c): assembly of the heat-product formula for even n = 2p, L = 2p + 1 + r:
    4 q² c_{2p}(H·H) = Σ_{c ≤ p} μ_{2c} Σ_{t < r+1+(p−c)} ((2p+2+2t)² − (2c)²) Q^{(2p+2+2t)² + (2c)²}.
  Odd diagonals vanish (parity), diagonals past n vanish (cg_far), even diagonals are Gaussian tails (win_even).
  Lean 4 core only, no axioms.
-/
import ym.HeatFac

namespace HeatAsm

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin MigdalCone

variable {R : Type} (K : DetChain.CRing R)

theorem mulS_zero : ∀ D, mulS K D K.zero = K.zero
  | 0 => rfl
  | _ + 1 => by show K.add K.zero K.zero = K.zero; lib_ring

theorem sumN_succ (f : Nat → R) (n : Nat) : QBinom.sumN K f (n + 1) = K.add (QBinom.sumN K f n) (f n) := rfl

theorem le2 (c e : Nat) : 2 * c ≤ 2 * (c + e) := by
  rw [show 2 * (c + e) = 2 * c + 2 * e by lib_nat]; exact Nat.le_add_right _ _

/-- an even diagonal D = 2c of c_{2(c+e)} -/
theorem diag_even (Q : R) (c e r : Nat) :
    QBinom.sumN K (fun i => cgw K Q (2 * (c + e)) (2 * c) i) ((2 * (c + e) + 1 + r) - 2 * c)
      = QBinom.sumN K (fun t => wgt K Q (2 * (c + e) + 2 + 2 * t) (2 * c)) (r + 1 + ((c + e) - c)) := by
  rw [show 2 * (c + e) + 1 + r = 2 * c + (e + (r + 1 + e)) by lib_nat, LibNatSub.add_sub_l, LibNatSub.add_sub_l]
  rw [QBinom.sumN_ext K _ (fun i => K.mul (cN K (lp (2 * c + 2 * e) (i + (i + 2 * c))))
      (wgt K Q (i + (i + 2 * c) + 2) (2 * c))) (fun i => by
        show K.mul (cN K (Fusion.cg i (i + 2 * c) (2 * (c + e)))) _ = _
        rw [cg_near i (2 * c) (2 * (c + e)) (le2 c e), show 2 * (c + e) = 2 * c + 2 * e by lib_nat]) _,
    win_even K (2 * c) e (r + 1 + e) (fun i => wgt K Q (i + (i + 2 * c) + 2) (2 * c))]
  exact QBinom.sumN_ext K _ _ (fun t => by
    show wgt K Q (e + t + (e + t + 2 * c) + 2) (2 * c) = _
    rw [show e + t + (e + t + 2 * c) + 2 = 2 * (c + e) + 2 + 2 * t by lib_nat]) _

/-- an odd diagonal D = 2c+1 of c_{2(c+1+e)} vanishes -/
theorem diag_odd (Q : R) (c e m : Nat) :
    QBinom.sumN K (fun i => cgw K Q (2 * (c + 1 + e)) (2 * c + 1) i) m = K.zero := by
  rw [QBinom.sumN_ext K _ (fun i => K.mul (cN K (lp (2 * c + 1 + 2 * e + 1) (i + (i + (2 * c + 1)))))
      (wgt K Q (i + (i + (2 * c + 1)) + 2) (2 * c + 1))) (fun i => by
        show K.mul (cN K (Fusion.cg i (i + (2 * c + 1)) (2 * (c + 1 + e)))) _ = _
        have hle : 2 * c + 1 ≤ 2 * (c + 1 + e) := by
          rw [show 2 * (c + 1 + e) = (2 * c + 1) + (1 + 2 * e) by lib_nat]; exact Nat.le_add_right _ _
        rw [cg_near i (2 * c + 1) _ hle, show 2 * (c + 1 + e) = 2 * c + 1 + 2 * e + 1 by lib_nat]) m]
  exact win_odd K (2 * c + 1) e m _

/-- **even n**: c_{2p} of the truncated heat list as a sum of Gaussian tails -/
theorem cgc_even (Q : R) (p r : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * p + 1 + r)) (hl K Q (2 * p + 1 + r)) (2 * p)) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun c => mulS K (2 * c)
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (r + 1 + (p - c)))) (p + 1) := by
  rw [cgc_heat, ThetaDup4.sumN_split]
  have ht : QBinom.sumN K (fun i => mulS K (2 * p + 1 + i)
      (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * p + 1 + i) j) ((2 * p + 1 + r) - (2 * p + 1 + i)))) r = K.zero :=
    sumN_zero_fn K _ (fun i => by
      rw [sumN_zero_fn K _ (fun j => by
        show K.mul (cN K (Fusion.cg j (j + (2 * p + 1 + i)) (2 * p))) _ = K.zero
        rw [cg_far j _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))]
        show K.mul K.zero _ = K.zero
        lib_ring), mulS_zero]) r
  rw [ht, sumN_succ K _ (2 * p), sumN_eo, sumN_succ K _ p]
  have ho : QBinom.sumN K (fun c => mulS K (2 * c + 1)
      (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * c + 1) j) ((2 * p + 1 + r) - (2 * c + 1)))) p = K.zero := by
    rw [ThetaDup3.sumN_ext_lt K _ (fun _ => K.zero) p (fun c hc => by
      match le_ex _ _ hc with
      | ⟨e, he⟩ =>
        show mulS K (2 * c + 1) (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * c + 1) j) ((2 * p + 1 + r) - (2 * c + 1)))
          = K.zero
        rw [he, diag_odd, mulS_zero]), sumN_zero]
  have hev : ∀ c, c ≤ p → mulS K (2 * c)
      (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * c) j) ((2 * p + 1 + r) - 2 * c))
      = mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (r + 1 + (p - c))) := by
    intro c hc
    match le_ex _ _ hc with
    | ⟨e, he⟩ => rw [he, diag_even]
  rw [ho, ThetaDup3.sumN_ext_lt K _ (fun c => mulS K (2 * c)
      (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (r + 1 + (p - c)))) p
      (fun c hc => hev c (Nat.le_of_lt hc))]
  rw [hev p (Nat.le_refl p)]
  generalize QBinom.sumN K (fun c => mulS K (2 * c)
      (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (r + 1 + (p - c)))) p = S
  lib_ring

end HeatAsm

#print axioms HeatAsm.mulS_zero
#print axioms HeatAsm.diag_even
#print axioms HeatAsm.diag_odd
#print axioms HeatAsm.cgc_even
