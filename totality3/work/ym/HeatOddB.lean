/-
  ym/HeatOddB — T45, G78m route (f), part 6d(g): the odd heat-product coefficient n = 2p+1, L = 2(p+1)+r:
    4 q² c_{2p+1} = A'·V₀ − B'·V₂ + X',   M_t = 2p+3+2t,  D_c = 2c+1,
  and in any ordered ring (0 ≤ Q):
    (2p+3)² B' V₀ ≤ 4 q² c_{2p+1} + (2p+1)² B' V₀,      4 q² c_{2p+1} ≤ A' V₀ + X'.
  Lean 4 core only, no axioms.
-/
import ym.HeatUp

namespace HeatOddB

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatAsm HeatAsmO HeatFac HeatFac2
  HeatLow MigdalCone

variable {R : Type} (K : DetChain.CRing R)

def Mo (p t : Nat) : Nat := 2 * p + 3 + 2 * t

def Ao (Q : R) (p T : Nat) : R := QBinom.sumN K (fun t => K.mul (cN K (Mo p t * Mo p t)) (pwR K Q (Mo p t * Mo p t))) T
def Bo (Q : R) (p T : Nat) : R := QBinom.sumN K (fun t => pwR K Q (Mo p t * Mo p t)) T
def V0 (Q : R) (p : Nat) : R := QBinom.sumN K (fun c => K.mul (mu K (2 * c + 1)) (pwR K Q ((2 * c + 1) * (2 * c + 1)))) (p + 1)
def V2 (Q : R) (p : Nat) : R := QBinom.sumN K (fun c => K.mul (mu K (2 * c + 1))
  (K.mul (cN K ((2 * c + 1) * (2 * c + 1))) (pwR K Q ((2 * c + 1) * (2 * c + 1))))) (p + 1)
def Xo (Q : R) (p r : Nat) : R := QBinom.sumN K (fun c => K.mul (mu K (2 * c + 1))
  (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * (r + 1 + t)) (2 * c + 1)) (p - c))) (p + 1)

theorem cgc_odd_fac (Q : R) (p r : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (p + 1) + r)) (hl K Q (2 * (p + 1) + r)) (2 * p + 1)) (pwR K (K.mul Q Q) 2))
      = K.add (K.add (K.mul (Ao K Q p (r + 1)) (V0 K Q p)) (K.neg (K.mul (Bo K Q p (r + 1)) (V2 K Q p)))) (Xo K Q p r) := by
  rw [cgc_odd]
  rw [QBinom.sumN_ext K _ (fun c => K.add
      (K.mul (mu K (2 * c + 1)) (QBinom.sumN K (fun t => K.mul (K.add (cN K (Mo p t * Mo p t))
        (K.neg (cN K ((2 * c + 1) * (2 * c + 1)))))
        (K.mul (pwR K Q (Mo p t * Mo p t)) (pwR K Q ((2 * c + 1) * (2 * c + 1))))) (r + 1)))
      (K.mul (mu K (2 * c + 1)) (QBinom.sumN K (fun i => wgt K Q (2 * p + 3 + 2 * (r + 1 + i)) (2 * c + 1)) (p - c))))
      (fun c => by
        rw [mulS_mu, ThetaDup4.sumN_split]
        rw [QBinom.sumN_ext K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))
          (fun t => K.mul (K.add (cN K (Mo p t * Mo p t)) (K.neg (cN K ((2 * c + 1) * (2 * c + 1)))))
            (K.mul (pwR K Q (Mo p t * Mo p t)) (pwR K Q ((2 * c + 1) * (2 * c + 1))))) (fun t => wgt_sep K Q _ _) (r + 1)]
        generalize QBinom.sumN K (fun t => K.mul (K.add (cN K (Mo p t * Mo p t)) (K.neg (cN K ((2 * c + 1) * (2 * c + 1)))))
            (K.mul (pwR K Q (Mo p t * Mo p t)) (pwR K Q ((2 * c + 1) * (2 * c + 1))))) (r + 1) = Z
        generalize QBinom.sumN K (fun i => wgt K Q (2 * p + 3 + 2 * (r + 1 + i)) (2 * c + 1)) (p - c) = Y
        generalize mu K (2 * c + 1) = a
        lib_ring) (p + 1),
    QBinom.sumN_add, fac]
  rfl

variable (O : ORing K)

theorem Xo_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) : O.le K.zero (Xo K Q p r) :=
  sum_nn K O _ (p + 1) (fun c hc => O.mul_nonneg _ _ (mu_nn K O h1 _) (sum_nn K O _ _ (fun _ _ =>
    wgt_nn K O h1 Q hQ _ _ (by
      show 2 * c + 1 ≤ 2 * p + 3 + 2 * (r + 1 + _)
      exact Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hc)))
        (Nat.le_trans (Nat.le_add_right (2 * p + 1) 2) (Nat.le_add_right _ _))))))

theorem Ao_ge (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p T : Nat) :
    O.le (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (Bo K Q p T)) (Ao K Q p T) := by
  show O.le (K.mul _ (QBinom.sumN K _ T)) _
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ T (fun t _ => O.mul_le_mul_right _ _ _
    (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul (Nat.le_add_right (2 * p + 3) (2 * t))
      (Nat.le_add_right (2 * p + 3) (2 * t)))) (AreaLower.pw_nn K O Q hQ h1 _))

theorem V2_le (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) :
    O.le (V2 K Q p) (K.mul (cN K ((2 * p + 1) * (2 * p + 1))) (V0 K Q p)) := by
  show O.le (QBinom.sumN K _ (p + 1)) (K.mul _ (QBinom.sumN K _ (p + 1)))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ (p + 1) (fun c hc => by
    show O.le (K.mul (mu K (2 * c + 1)) (K.mul (cN K ((2 * c + 1) * (2 * c + 1))) (pwR K Q ((2 * c + 1) * (2 * c + 1)))))
      (K.mul (cN K ((2 * p + 1) * (2 * p + 1))) (K.mul (mu K (2 * c + 1)) (pwR K Q ((2 * c + 1) * (2 * c + 1)))))
    have hc' : 2 * c + 1 ≤ 2 * p + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hc))
    have := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.mul_le_mul hc' hc'))
      (O.mul_nonneg _ _ (mu_nn K O h1 (2 * c + 1)) (AreaLower.pw_nn K O Q hQ h1 ((2 * c + 1) * (2 * c + 1))))
    rw [show K.mul (cN K ((2 * c + 1) * (2 * c + 1))) (K.mul (mu K (2 * c + 1)) (pwR K Q ((2 * c + 1) * (2 * c + 1))))
        = K.mul (mu K (2 * c + 1)) (K.mul (cN K ((2 * c + 1) * (2 * c + 1))) (pwR K Q ((2 * c + 1) * (2 * c + 1)))) by
      generalize cN K ((2 * c + 1) * (2 * c + 1)) = a; generalize mu K (2 * c + 1) = b
      generalize pwR K Q ((2 * c + 1) * (2 * c + 1)) = d
      lib_ring] at this
    exact this)

theorem V0_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) : O.le K.zero (V0 K Q p) :=
  sum_nn K O _ _ (fun _ _ => O.mul_nonneg _ _ (mu_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _))

theorem V2_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) : O.le K.zero (V2 K Q p) :=
  sum_nn K O _ _ (fun _ _ => O.mul_nonneg _ _ (mu_nn K O h1 _)
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)))

theorem Bo_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p T : Nat) : O.le K.zero (Bo K Q p T) :=
  sum_nn K O _ _ (fun _ _ => AreaLower.pw_nn K O Q hQ h1 _)

theorem cgc_odd_low (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) :
    O.le (K.mul (cN K ((2 * p + 3) * (2 * p + 3))) (K.mul (Bo K Q p (r + 1)) (V0 K Q p)))
      (K.add (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (p + 1) + r)) (hl K Q (2 * (p + 1) + r)) (2 * p + 1))
          (pwR K (K.mul Q Q) 2)))
        (K.mul (Bo K Q p (r + 1)) (K.mul (cN K ((2 * p + 1) * (2 * p + 1))) (V0 K Q p)))) := by
  rw [cgc_odd_fac]
  have hA := O.mul_le_mul_right _ _ _ (Ao_ge K O h1 Q hQ p (r + 1)) (V0_nn K O h1 Q hQ p)
  have hW := O.mul_le_mul_right _ _ _ (V2_le K O h1 Q hQ p) (Bo_nn K O h1 Q hQ p (r + 1))
  have hX := Xo_nn K O h1 Q hQ p r
  have hD := O.add_le_add _ _ _ _ hW (O.le_refl (K.neg (K.mul (V2 K Q p) (Bo K Q p (r + 1)))))
  have hS := O.add_le_add _ _ _ _ hA (O.add_le_add _ _ _ _ hX hD)
  generalize Ao K Q p (r + 1) = A at hA hS ⊢
  generalize Bo K Q p (r + 1) = B at hA hW hD hS ⊢
  generalize V0 K Q p = W at hA hW hD hS ⊢
  generalize V2 K Q p = V at hW hD hS ⊢
  generalize Xo K Q p r = X at hX hS ⊢
  generalize cN K ((2 * p + 3) * (2 * p + 3)) = m at hA hS ⊢
  generalize cN K ((2 * p + 1) * (2 * p + 1)) = n at hW hD hS ⊢
  rw [show K.add (K.mul (K.mul m B) W) (K.add K.zero (K.add (K.mul V B) (K.neg (K.mul V B)))) = K.mul m (K.mul B W) by
    lib_ring] at hS
  rw [show K.add (K.mul A W) (K.add X (K.add (K.mul (K.mul n W) B) (K.neg (K.mul V B))))
    = K.add (K.add (K.add (K.mul A W) (K.neg (K.mul B V))) X) (K.mul B (K.mul n W)) by lib_ring] at hS
  exact hS

theorem cgc_odd_up (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) :
    O.le (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (p + 1) + r)) (hl K Q (2 * (p + 1) + r)) (2 * p + 1))
        (pwR K (K.mul Q Q) 2)))
      (K.add (K.mul (Ao K Q p (r + 1)) (V0 K Q p)) (Xo K Q p r)) := by
  rw [cgc_odd_fac]
  have hBW := O.mul_nonneg _ _ (Bo_nn K O h1 Q hQ p (r + 1)) (V2_nn K O h1 Q hQ p)
  have hS := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.add (K.mul (Ao K Q p (r + 1)) (V0 K Q p))
    (K.neg (K.mul (Bo K Q p (r + 1)) (V2 K Q p)))) (Xo K Q p r))) hBW
  generalize Ao K Q p (r + 1) = A at hS ⊢
  generalize K.mul (Bo K Q p (r + 1)) (V2 K Q p) = V at hS ⊢
  generalize V0 K Q p = W at hS ⊢
  generalize Xo K Q p r = X at hS ⊢
  rw [show K.add (K.add (K.add (K.mul A W) (K.neg V)) X) K.zero = K.add (K.add (K.mul A W) (K.neg V)) X by lib_ring,
    show K.add (K.add (K.add (K.mul A W) (K.neg V)) X) V = K.add (K.mul A W) X by lib_ring] at hS
  exact hS

end HeatOddB

#print axioms HeatOddB.cgc_odd_fac
#print axioms HeatOddB.Xo_nn
#print axioms HeatOddB.Ao_ge
#print axioms HeatOddB.V2_le
#print axioms HeatOddB.V0_nn
#print axioms HeatOddB.V2_nn
#print axioms HeatOddB.Bo_nn
#print axioms HeatOddB.cgc_odd_low
#print axioms HeatOddB.cgc_odd_up
