/-
  ym/HeadPolyO — T45, G78m 6f-A′-2g, odd n = 2p + 1: the band sum as Q^{m}·(a difference of monomial double sums).
      BandO p T = Q^{mO p} · ( Σ_{c≤p} Σ_{t<T} pcO·Q^{poE} − Σ_{c≤p+1} Σ_{t<T} ncO·Q^{neO} )
  with mO = 4p+5+(2p+3)²+1,
      pcO = 2(2p+3)(2(p+2+t+c))(2(p+1+t−c)),   poE = 4t(2p+3+t) + 4c² + 4c,
      ncO = μ_c(2p+2)(2(p+2+t+c))(2(p+2+t−c)), neO = 4t(2p+4+t) + 4c² + 1,
  in the form CellPoly.Z of the interval certificates.
    keyP, keyN, termP, termN, lin1, lin2, outer2, dbl1, bandO_split, bandO_poly
  Lean 4 core only, no axioms.
-/
import ym.DiagBandO
import ym.HeadPolyE

namespace HeadPolyO

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone HeatLRPair
open DiagStep DiagSum DiagBox DiagOdd DiagOddBox

def mO (p : Nat) : Nat := 4 * p + 5 + (2 * p + 3) * (2 * p + 3) + 1
def pcO (p c t : Nat) : Nat := 2 * (2 * p + 3) * (2 * (p + 2 + t + c)) * (2 * (p + 1 + t - c))
def poE (p c t : Nat) : Nat := 4 * t * (2 * p + 3 + t) + 4 * c * c + 4 * c
def ncO (p c t : Nat) : Nat := HeadPolyE.muN c * ((2 * p + 2) * (2 * (p + 2 + t + c)) * (2 * (p + 2 + t - c)))
def neO (p c t : Nat) : Nat := 4 * t * (2 * p + 4 + t) + 4 * c * c + 1

variable {R : Type} (K : DetChain.CRing R)

theorem keyP (A0 two Cy Cb pa py pb Mx P1 : R) (H : K.mul Mx P1 = K.mul pa (K.mul py pb)) :
    K.mul A0 (K.mul pa (K.mul two (K.mul (K.mul Cy py) (K.mul Cb pb))))
      = K.mul Mx (K.mul (K.mul (K.mul (K.mul two A0) Cy) Cb) P1) := by
  have e : K.mul Mx (K.mul (K.mul (K.mul (K.mul two A0) Cy) Cb) P1)
      = K.mul (K.mul (K.mul (K.mul two A0) Cy) Cb) (K.mul Mx P1) := by lib_ring
  rw [e, H]
  lib_ring

theorem keyN (B0 mu Cy Cb py pb Mx P2 : R) (H : K.mul Mx P2 = K.mul py pb) :
    K.mul B0 (K.mul mu (K.mul (K.mul Cy py) (K.mul Cb pb)))
      = K.mul Mx (K.mul (K.mul mu (K.mul (K.mul B0 Cy) Cb)) P2) := by
  have e : K.mul Mx (K.mul (K.mul mu (K.mul (K.mul B0 Cy) Cb)) P2)
      = K.mul (K.mul mu (K.mul (K.mul B0 Cy) Cb)) (K.mul Mx P2) := by lib_ring
  rw [e, H]
  lib_ring

theorem termP (Q : R) (p c t : Nat) (hc : c ≤ p) :
    K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))))
      = K.mul (pwR K Q (mO p)) (K.mul (cN K (pcO p c t)) (pwR K Q (poE p c t))) := by
  obtain ⟨r, hr⟩ := Nat.le.dest hc
  subst hr
  have hb : c + r + 1 + t - c = r + 1 + t := by
    rw [show c + r + 1 + t = c + (r + 1 + t) by lib_nat]; exact LibNatSub.add_sub_l _ _
  have hP : cN K (pcO (c + r) c t) = K.mul (K.mul (K.mul (cN K 2) (cN K (2 * (c + r) + 3)))
      (cN K (2 * (2 * c + 1 + (r + 1 + t))))) (cN K (2 * (r + 1 + t))) := by
    unfold pcO
    rw [hb, show c + r + 2 + t + c = 2 * c + 1 + (r + 1 + t) by lib_nat,
      SU2CharExp.cN_mul K (2 * (2 * (c + r) + 3) * (2 * (2 * c + 1 + (r + 1 + t)))),
      SU2CharExp.cN_mul K (2 * (2 * (c + r) + 3)), SU2CharExp.cN_mul K 2 (2 * (c + r) + 3)]
  have H : K.mul (pwR K Q (mO (c + r))) (pwR K Q (poE (c + r) c t))
      = K.mul (pwR K Q (4 * (c + r) + 5)) (K.mul (pwR K Q (2 * (2 * c + 1 + (r + 1 + t)) * (2 * c + 1 + (r + 1 + t))))
          (pwR K Q (2 * (r + 1 + t) * (r + 1 + t)))) := by
    rw [← DiagStep.pw_split K Q (2 * (2 * c + 1 + (r + 1 + t)) * (2 * c + 1 + (r + 1 + t))) (2 * (r + 1 + t) * (r + 1 + t)) _ rfl,
      ← DiagStep.pw_split K Q (4 * (c + r) + 5) _ _ rfl, ← DiagStep.pw_split K Q (mO (c + r)) (poE (c + r) c t) _ rfl]
    exact congrArg (pwR K Q) (by unfold mO poE; lib_nat)
  rw [show 2 * (c + r) + 3 + 2 * t = (2 * c + 1) + 2 * (r + 1 + t) by lib_nat, wgt_ff K Q (2 * c + 1) (r + 1 + t),
    HeatLRPair.mulS_two K (2 * c), hP]
  unfold DiagStep.FF
  exact keyP K _ _ _ _ _ _ _ _ _ H

theorem termN (Q : R) (p c t : Nat) (hc : c ≤ p + 1) :
    K.mul (cN K (2 * p + 2)) (mulS K (2 * c) (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)))
      = K.mul (pwR K Q (mO p)) (K.mul (cN K (ncO p c t)) (pwR K Q (neO p c t))) := by
  obtain ⟨r, hr⟩ := Nat.le.dest hc
  have hp1 : p + 1 = c + r := hr.symm
  have hb : p + 2 + t - c = r + 1 + t := by
    rw [show p + 2 + t = c + (r + 1 + t) by rw [show p + 2 + t = (p + 1) + 1 + t by lib_nat, hp1]; lib_nat]
    exact LibNatSub.add_sub_l _ _
  have hy : p + 2 + t + c = 2 * c + (r + 1 + t) := by
    rw [show p + 2 + t + c = (p + 1) + 1 + t + c by lib_nat, hp1]; lib_nat
  have hN : cN K (ncO p c t) = K.mul (cN K (HeadPolyE.muN c))
      (K.mul (K.mul (cN K (2 * p + 2)) (cN K (2 * (2 * c + (r + 1 + t))))) (cN K (2 * (r + 1 + t)))) := by
    unfold ncO
    rw [hb, hy, SU2CharExp.cN_mul K (HeadPolyE.muN c), SU2CharExp.cN_mul K ((2 * p + 2) * (2 * (2 * c + (r + 1 + t)))),
      SU2CharExp.cN_mul K (2 * p + 2) (2 * (2 * c + (r + 1 + t)))]
  have H : K.mul (pwR K Q (mO p)) (pwR K Q (neO p c t))
      = K.mul (pwR K Q (2 * (2 * c + (r + 1 + t)) * (2 * c + (r + 1 + t)))) (pwR K Q (2 * (r + 1 + t) * (r + 1 + t))) := by
    rw [← DiagStep.pw_split K Q (2 * (2 * c + (r + 1 + t)) * (2 * c + (r + 1 + t))) (2 * (r + 1 + t) * (r + 1 + t)) _ rfl,
      ← DiagStep.pw_split K Q (mO p) (neO p c t) _ rfl]
    refine congrArg (pwR K Q) ?_
    unfold mO neO
    rw [show 4 * p + 5 + (2 * p + 3) * (2 * p + 3) + 1 + (4 * t * (2 * p + 4 + t) + 4 * c * c + 1)
        = 4 * (p + 1) + 1 + (2 * (p + 1) + 1) * (2 * (p + 1) + 1) + 1 + (4 * t * (2 * (p + 1) + 2 + t) + 4 * c * c + 1) by lib_nat,
      hp1]
    lib_nat
  rw [show 2 * (p + 1) + 2 + 2 * t = 2 * c + 2 * (r + 1 + t) by rw [hp1]; lib_nat, wgt_ff K Q (2 * c) (r + 1 + t),
    HeadPolyE.mu_mulS K _ c, hN]
  unfold DiagStep.FF
  exact keyN K _ _ _ _ _ _ _ _ H

theorem lin1 (b : R) (D : Nat) (w : Nat → R) : ∀ T,
    K.mul b (mulS K D (QBinom.sumN K w T)) = QBinom.sumN K (fun t => K.mul b (mulS K D (w t))) T
  | 0 => by
    show K.mul b (mulS K D K.zero) = K.zero
    rw [HeatAsm.mulS_zero K]; lib_ring
  | T + 1 => by
    show K.mul b (mulS K D (K.add (QBinom.sumN K w T) (w T)))
      = K.add (QBinom.sumN K (fun t => K.mul b (mulS K D (w t))) T) (K.mul b (mulS K D (w T)))
    rw [mulS_add K, ← lin1 b D w T]
    generalize mulS K D (QBinom.sumN K w T) = x; generalize mulS K D (w T) = y; lib_ring

theorem lin2 (a u : R) (D : Nat) (w : Nat → R) (T : Nat) :
    K.mul a (K.mul u (mulS K D (QBinom.sumN K w T))) = QBinom.sumN K (fun t => K.mul a (K.mul u (mulS K D (w t)))) T := by
  rw [show K.mul a (K.mul u (mulS K D (QBinom.sumN K w T))) = K.mul (K.mul a u) (mulS K D (QBinom.sumN K w T)) by lib_ring,
    lin1 K (K.mul a u) D w T]
  exact ThetaDup3.sumN_ext_lt K _ _ T (fun t _ => by show K.mul (K.mul a u) (mulS K D (w t)) = _; lib_ring)

theorem outer2 (a u : R) (F : Nat → R) : ∀ C,
    K.mul a (K.mul u (QBinom.sumN K F C)) = QBinom.sumN K (fun c => K.mul a (K.mul u (F c))) C
  | 0 => by show K.mul a (K.mul u K.zero) = K.zero; lib_ring
  | C + 1 => by
    show K.mul a (K.mul u (K.add (QBinom.sumN K F C) (F C)))
      = K.add (QBinom.sumN K (fun c => K.mul a (K.mul u (F c))) C) (K.mul a (K.mul u (F C)))
    rw [← outer2 a u F C]
    generalize QBinom.sumN K F C = x; generalize F C = y; lib_ring

theorem dbl1 (M : R) (X : Nat → Nat → R) (T : Nat) : ∀ C,
    QBinom.sumN K (fun c => QBinom.sumN K (fun t => K.mul M (X c t)) T) C
      = K.mul M (QBinom.sumN K (fun c => QBinom.sumN K (fun t => X c t) T) C)
  | 0 => by show K.zero = K.mul M K.zero; lib_ring
  | C + 1 => by
    show K.add (QBinom.sumN K (fun c => QBinom.sumN K (fun t => K.mul M (X c t)) T) C)
        (QBinom.sumN K (fun t => K.mul M (X C t)) T)
      = K.mul M (K.add (QBinom.sumN K (fun c => QBinom.sumN K (fun t => X c t) T) C) (QBinom.sumN K (fun t => X C t) T))
    rw [dbl1 M X T C, QBinom.sumN_mul K M (fun t => X C t) T]
    generalize QBinom.sumN K (fun c => QBinom.sumN K (fun t => X c t) T) C = x
    generalize QBinom.sumN K (fun t => X C t) T = y; lib_ring

theorem bandO_split (Q : R) (p T : Nat) :
    DiagBandO.BandO K Q p T = K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (QBinom.sumN K (fun c => DiagBandO.SP K Q p c T) (p + 1))))
      (K.neg (K.mul (cN K (2 * p + 2)) (QBinom.sumN K (fun c => DiagBandO.SN K Q p c T) (p + 1 + 1)))) := by
  have e1 : QBinom.sumN K (fun c => DiagBandO.SP K Q p c T) (p + 1)
      = K.add (DiagBandO.SP K Q p 0 T) (QBinom.sumN K (fun c => DiagBandO.SP K Q p (c + 1) T) p) :=
    QBinom.sumN_shift K _ p
  have e2 : QBinom.sumN K (fun c => DiagBandO.SN K Q p c T) (p + 1 + 1)
      = K.add (DiagBandO.SN K Q p 0 T) (K.add (DiagBandO.SN K Q p (0 + 1) T)
          (QBinom.sumN K (fun c => DiagBandO.SN K Q p (c + 1 + 1) T) p)) :=
    (QBinom.sumN_shift K _ (p + 1)).trans
      (congrArg (K.add (DiagBandO.SN K Q p 0 T)) (QBinom.sumN_shift K (fun c => DiagBandO.SN K Q p (c + 1) T) p))
  rw [e1, e2]
  unfold DiagBandO.BandO DiagBandO.E0 DiagBandO.DC DiagBandO.N0
  rw [QBinom.sumN_add, QBinom.sumN_mul, QBinom.sumN_mul, sumN_negmul K]
  generalize DiagBandO.SP K Q p 0 T = a0
  generalize QBinom.sumN K (fun c => DiagBandO.SP K Q p (c + 1) T) p = aS
  generalize DiagBandO.SN K Q p 0 T = n0
  generalize DiagBandO.SN K Q p (0 + 1) T = n1
  generalize QBinom.sumN K (fun c => DiagBandO.SN K Q p (c + 1 + 1) T) p = nS
  generalize cN K (2 * p + 3) = A; generalize pwR K Q (4 * p + 5) = w; generalize cN K (2 * p + 2) = B
  lib_ring

/-- **the odd band sum as Q^{mO p} times a CellPoly difference** -/
theorem bandO_poly (Q : R) (p T : Nat) :
    DiagBandO.BandO K Q p T
      = K.mul (pwR K Q (mO p)) (CellPoly.Z K Q (pcO p) (poE p) (ncO p) (neO p) (p + 1) (p + 1 + 1) T) := by
  have hp : K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (QBinom.sumN K (fun c => DiagBandO.SP K Q p c T) (p + 1)))
      = K.mul (pwR K Q (mO p)) (CellPoly.S2 K Q (pcO p) (poE p) (p + 1) T) :=
    (outer2 K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (fun c => DiagBandO.SP K Q p c T) (p + 1)).trans
      ((ThetaDup3.sumN_ext_lt K
        (fun c => K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (DiagBandO.SP K Q p c T)))
        (fun c => QBinom.sumN K (fun t => K.mul (pwR K Q (mO p)) (K.mul (cN K (pcO p c t)) (pwR K Q (poE p c t)))) T)
        (p + 1)
        (fun c hc => (lin2 K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (2 * c + 1)
            (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) T).trans
          (ThetaDup3.sumN_ext_lt K _ _ T (fun t _ => termP K Q p c t (Nat.le_of_lt_succ hc))))).trans
      (dbl1 K (pwR K Q (mO p)) (fun c t => K.mul (cN K (pcO p c t)) (pwR K Q (poE p c t))) T (p + 1)))
  have hn : K.mul (cN K (2 * p + 2)) (QBinom.sumN K (fun c => DiagBandO.SN K Q p c T) (p + 1 + 1))
      = K.mul (pwR K Q (mO p)) (CellPoly.S2 K Q (ncO p) (neO p) (p + 1 + 1) T) :=
    (QBinom.sumN_mul K (cN K (2 * p + 2)) (fun c => DiagBandO.SN K Q p c T) (p + 1 + 1)).symm.trans
      ((ThetaDup3.sumN_ext_lt K
        (fun c => K.mul (cN K (2 * p + 2)) (DiagBandO.SN K Q p c T))
        (fun c => QBinom.sumN K (fun t => K.mul (pwR K Q (mO p)) (K.mul (cN K (ncO p c t)) (pwR K Q (neO p c t)))) T)
        (p + 1 + 1)
        (fun c hc => (lin1 K (cN K (2 * p + 2)) (2 * c) (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * c)) T).trans
          (ThetaDup3.sumN_ext_lt K _ _ T (fun t _ => termN K Q p c t (Nat.le_of_lt_succ hc))))).trans
      (dbl1 K (pwR K Q (mO p)) (fun c t => K.mul (cN K (ncO p c t)) (pwR K Q (neO p c t))) T (p + 1 + 1)))
  rw [bandO_split K Q p T, hp, hn]
  unfold CellPoly.Z
  generalize pwR K Q (mO p) = M; generalize CellPoly.S2 K Q (pcO p) (poE p) (p + 1) T = x
  generalize CellPoly.S2 K Q (ncO p) (neO p) (p + 1 + 1) T = y; lib_ring

end HeadPolyO

#print axioms HeadPolyO.keyP
#print axioms HeadPolyO.keyN
#print axioms HeadPolyO.termP
#print axioms HeadPolyO.termN
#print axioms HeadPolyO.lin1
#print axioms HeadPolyO.lin2
#print axioms HeadPolyO.outer2
#print axioms HeadPolyO.dbl1
#print axioms HeadPolyO.bandO_split
#print axioms HeadPolyO.bandO_poly
