/-
  ym/HeatAsmO — T45, G78m route (f), part 6d(c'): the heat-product formula for odd n = 2p + 1, L = 2(p+1) + r:
    4 q² c_{2p+1}(H·H) = Σ_{c ≤ p} μ_{2c+1} Σ_{t < r+1+(p−c)} ((2p+3+2t)² − (2c+1)²) Q^{(2p+3+2t)² + (2c+1)²}.
  Lean 4 core only, no axioms.
-/
import ym.HeatAsm

namespace HeatAsmO

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone

variable {R : Type} (K : DetChain.CRing R)

/-- an odd diagonal D = 2c+1 of c_{2(c+e)+1} -/
theorem diag_oddO (Q : R) (c e r : Nat) :
    QBinom.sumN K (fun i => cgw K Q (2 * (c + e) + 1) (2 * c + 1) i) ((2 * (c + e + 1) + r) - (2 * c + 1))
      = QBinom.sumN K (fun t => wgt K Q (2 * (c + e) + 3 + 2 * t) (2 * c + 1)) (r + 1 + ((c + e) - c)) := by
  rw [show 2 * (c + e + 1) + r = (2 * c + 1) + (e + (r + 1 + e)) by lib_nat, LibNatSub.add_sub_l, LibNatSub.add_sub_l]
  have hle : 2 * c + 1 ≤ 2 * (c + e) + 1 := Nat.succ_le_succ (le2 c e)
  rw [QBinom.sumN_ext K _ (fun i => K.mul (cN K (lp (2 * c + 1 + 2 * e) (i + (i + (2 * c + 1)))))
      (wgt K Q (i + (i + (2 * c + 1)) + 2) (2 * c + 1))) (fun i => by
        show K.mul (cN K (Fusion.cg i (i + (2 * c + 1)) (2 * (c + e) + 1))) _ = _
        rw [cg_near i (2 * c + 1) _ hle, show 2 * (c + e) + 1 = 2 * c + 1 + 2 * e by lib_nat]) _,
    win_even K (2 * c + 1) e (r + 1 + e) (fun i => wgt K Q (i + (i + (2 * c + 1)) + 2) (2 * c + 1))]
  exact QBinom.sumN_ext K _ _ (fun t => by
    show wgt K Q (e + t + (e + t + (2 * c + 1)) + 2) (2 * c + 1) = _
    rw [show e + t + (e + t + (2 * c + 1)) + 2 = 2 * (c + e) + 3 + 2 * t by lib_nat]) _

/-- an even diagonal D = 2c of c_{2(c+e)+1} vanishes -/
theorem diag_evenO (Q : R) (c e m : Nat) :
    QBinom.sumN K (fun i => cgw K Q (2 * (c + e) + 1) (2 * c) i) m = K.zero := by
  rw [QBinom.sumN_ext K _ (fun i => K.mul (cN K (lp (2 * c + 2 * e + 1) (i + (i + 2 * c))))
      (wgt K Q (i + (i + 2 * c) + 2) (2 * c))) (fun i => by
        show K.mul (cN K (Fusion.cg i (i + 2 * c) (2 * (c + e) + 1))) _ = _
        have hle : 2 * c ≤ 2 * (c + e) + 1 := Nat.le_succ_of_le (le2 c e)
        rw [cg_near i (2 * c) _ hle, show 2 * (c + e) + 1 = 2 * c + 2 * e + 1 by lib_nat]) m]
  exact win_odd K (2 * c) e m _

/-- **odd n** -/
theorem cgc_odd (Q : R) (p r : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (p + 1) + r)) (hl K Q (2 * (p + 1) + r)) (2 * p + 1))
        (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun c => mulS K (2 * c + 1)
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (r + 1 + (p - c)))) (p + 1) := by
  rw [cgc_heat, ThetaDup4.sumN_split]
  have ht : QBinom.sumN K (fun i => mulS K (2 * (p + 1) + i)
      (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * (p + 1) + i) j) ((2 * (p + 1) + r) - (2 * (p + 1) + i)))) r
      = K.zero :=
    sumN_zero_fn K _ (fun i => by
      rw [sumN_zero_fn K _ (fun j => by
        show K.mul (cN K (Fusion.cg j (j + (2 * (p + 1) + i)) (2 * p + 1))) _ = K.zero
        rw [cg_far j _ _ (by
          rw [show 2 * (p + 1) + i = (2 * p + 1) + 1 + i by lib_nat]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))]
        show K.mul K.zero _ = K.zero
        lib_ring), mulS_zero]) r
  rw [ht, sumN_eo]
  have he0 : QBinom.sumN K (fun c => mulS K (2 * c)
      (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * c) j) ((2 * (p + 1) + r) - 2 * c))) (p + 1) = K.zero := by
    rw [ThetaDup3.sumN_ext_lt K _ (fun _ => K.zero) (p + 1) (fun c hc => by
      match le_ex _ _ (Nat.le_of_lt_succ hc) with
      | ⟨e, he⟩ =>
        show mulS K (2 * c) (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * c) j) ((2 * (p + 1) + r) - 2 * c))
          = K.zero
        rw [he, diag_evenO, mulS_zero]), sumN_zero]
  rw [he0, ThetaDup3.sumN_ext_lt K _ (fun c => mulS K (2 * c + 1)
      (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (r + 1 + (p - c)))) (p + 1)
      (fun c hc => by
        match le_ex _ _ (Nat.le_of_lt_succ hc) with
        | ⟨e, he⟩ =>
          show mulS K (2 * c + 1) (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * c + 1) j)
            ((2 * (p + 1) + r) - (2 * c + 1))) = _
          rw [he, diag_oddO])]
  lib_ring

end HeatAsmO

#print axioms HeatAsmO.diag_oddO
#print axioms HeatAsmO.diag_evenO
#print axioms HeatAsmO.cgc_odd
