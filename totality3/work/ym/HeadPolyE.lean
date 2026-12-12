/-
  ym/HeadPolyE — T45, G78m 6f-A′-2g, even n = 2p: the band sum as Q^{m}·(a difference of monomial double sums).
      BandE p T = Q^{mE p} · ( Σ_{c≤p} Σ_{t<T} pcE·Q^{peE} − Σ_{c≤p} Σ_{t<T} ncE·Q^{neE} )
  with y = p+1+t+c, b = p+1+t−c, μ_0 = 1, μ_{c+1} = 2,
      mE = 4p+3+4(p+1)²,  pcE = μ_c(2p+2)(2y)(2b),  peE = 4t(2p+2+t) + 4c²,
                          ncE = 2(2p+1)(2(y+1))(2b),  neE = 4t(2p+2+t) + 4c² + 4t + 4c + 3,
  in the form CellPoly.Z of the interval certificates.
    mu_mulS, key, termE, boxC_sum, in1, dbl, bandE_poly
  Lean 4 core only, no axioms.
-/
import ym.DiagBandE
import ym.CellPoly

namespace HeadPolyE

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone HeatLRPair
open DiagStep DiagSum DiagBox

def muN : Nat → Nat
  | 0 => 1
  | _ + 1 => 2

def mE (p : Nat) : Nat := 4 * p + 3 + 4 * (p + 1) * (p + 1)
def pcE (p c t : Nat) : Nat := muN c * ((2 * p + 2) * (2 * (p + 1 + t + c)) * (2 * (p + 1 + t - c)))
def peE (p c t : Nat) : Nat := 4 * t * (2 * p + 2 + t) + 4 * c * c
def ncE (p c t : Nat) : Nat := 2 * (2 * p + 1) * (2 * (p + 1 + t + c + 1)) * (2 * (p + 1 + t - c))
def neE (p c t : Nat) : Nat := 4 * t * (2 * p + 2 + t) + 4 * c * c + 4 * t + 4 * c + 3

variable {R : Type} (K : DetChain.CRing R)

theorem mu_mulS (X : R) : ∀ c, mulS K (2 * c) X = K.mul (cN K (muN c)) X
  | 0 => by show X = K.mul (K.add K.one K.zero) X; lib_ring
  | c + 1 => HeatLRPair.mulS_two K (2 * c + 1) X

theorem key (A0 B0 mu Cy Cb Cy1 two pa py pb pn Mx P1 P2 : R) (H1 : K.mul Mx P1 = K.mul pa (K.mul py pb))
    (H2 : K.mul Mx P2 = K.mul pn pb) :
    K.add (K.mul A0 (K.mul pa (K.mul mu (K.mul (K.mul Cy py) (K.mul Cb pb)))))
        (K.neg (K.mul B0 (K.mul two (K.mul (K.mul Cy1 pn) (K.mul Cb pb)))))
      = K.mul Mx (K.add (K.mul (K.mul mu (K.mul (K.mul A0 Cy) Cb)) P1)
          (K.neg (K.mul (K.mul (K.mul (K.mul two B0) Cy1) Cb) P2))) := by
  have e : K.mul Mx (K.add (K.mul (K.mul mu (K.mul (K.mul A0 Cy) Cb)) P1)
          (K.neg (K.mul (K.mul (K.mul (K.mul two B0) Cy1) Cb) P2)))
      = K.add (K.mul (K.mul mu (K.mul (K.mul A0 Cy) Cb)) (K.mul Mx P1))
          (K.neg (K.mul (K.mul (K.mul (K.mul two B0) Cy1) Cb) (K.mul Mx P2))) := by lib_ring
  rw [e, H1, H2]
  lib_ring

theorem termE (Q : R) (p c t : Nat) (hc : c ≤ p) :
    DiagBandE.pairTE K Q p c t = K.mul (pwR K Q (mE p))
      (K.add (K.mul (cN K (pcE p c t)) (pwR K Q (peE p c t))) (K.neg (K.mul (cN K (ncE p c t)) (pwR K Q (neE p c t))))) := by
  obtain ⟨r, hr⟩ := Nat.le.dest hc
  subst hr
  have hb : c + r + 1 + t - c = r + 1 + t := by
    rw [show c + r + 1 + t = c + (r + 1 + t) by lib_nat]; exact LibNatSub.add_sub_l _ _
  have hP : cN K (pcE (c + r) c t) = K.mul (cN K (muN c))
      (K.mul (K.mul (cN K (2 * (c + r) + 2)) (cN K (2 * (2 * c + (r + 1 + t))))) (cN K (2 * (r + 1 + t)))) := by
    unfold pcE
    rw [hb, show c + r + 1 + t + c = 2 * c + (r + 1 + t) by lib_nat, SU2CharExp.cN_mul K (muN c),
      SU2CharExp.cN_mul K ((2 * (c + r) + 2) * (2 * (2 * c + (r + 1 + t)))),
      SU2CharExp.cN_mul K (2 * (c + r) + 2) (2 * (2 * c + (r + 1 + t)))]
  have hN : cN K (ncE (c + r) c t) = K.mul (K.mul (K.mul (cN K 2) (cN K (2 * (c + r) + 1)))
      (cN K (2 * (2 * c + 1 + (r + 1 + t))))) (cN K (2 * (r + 1 + t))) := by
    unfold ncE
    rw [hb, show c + r + 1 + t + c + 1 = 2 * c + 1 + (r + 1 + t) by lib_nat,
      SU2CharExp.cN_mul K (2 * (2 * (c + r) + 1) * (2 * (2 * c + 1 + (r + 1 + t)))),
      SU2CharExp.cN_mul K (2 * (2 * (c + r) + 1)), SU2CharExp.cN_mul K 2 (2 * (c + r) + 1)]
  have H1 : K.mul (pwR K Q (mE (c + r))) (pwR K Q (peE (c + r) c t))
      = K.mul (pwR K Q (4 * (c + r) + 3)) (K.mul (pwR K Q (2 * (2 * c + (r + 1 + t)) * (2 * c + (r + 1 + t))))
          (pwR K Q (2 * (r + 1 + t) * (r + 1 + t)))) := by
    rw [← DiagStep.pw_split K Q (2 * (2 * c + (r + 1 + t)) * (2 * c + (r + 1 + t))) (2 * (r + 1 + t) * (r + 1 + t)) _ rfl,
      ← DiagStep.pw_split K Q (4 * (c + r) + 3) _ _ rfl, ← DiagStep.pw_split K Q (mE (c + r)) (peE (c + r) c t) _ rfl]
    exact congrArg (pwR K Q) (by unfold mE peE; lib_nat)
  have H2 : K.mul (pwR K Q (mE (c + r))) (pwR K Q (neE (c + r) c t))
      = K.mul (pwR K Q (2 * (2 * c + 1 + (r + 1 + t)) * (2 * c + 1 + (r + 1 + t)))) (pwR K Q (2 * (r + 1 + t) * (r + 1 + t))) := by
    rw [← DiagStep.pw_split K Q (2 * (2 * c + 1 + (r + 1 + t)) * (2 * c + 1 + (r + 1 + t))) (2 * (r + 1 + t) * (r + 1 + t)) _ rfl,
      ← DiagStep.pw_split K Q (mE (c + r)) (neE (c + r) c t) _ rfl]
    exact congrArg (pwR K Q) (by unfold mE neE; lib_nat)
  unfold DiagBandE.pairTE
  rw [show 2 * (c + r) + 2 + 2 * t = 2 * c + 2 * (r + 1 + t) by lib_nat, wgt_ff K Q (2 * c) (r + 1 + t),
    show 2 * (c + r) + 3 + 2 * t = (2 * c + 1) + 2 * (r + 1 + t) by lib_nat, wgt_ff K Q (2 * c + 1) (r + 1 + t),
    mu_mulS K _ c, HeatLRPair.mulS_two K (2 * c), hP, hN]
  unfold DiagStep.FF
  exact key K _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2

theorem boxC_sum (Q : R) (p c : Nat) : ∀ T,
    DiagBandE.BoxC K Q p c T T = QBinom.sumN K (fun t => DiagBandE.pairTE K Q p c t) T
  | 0 => by
    unfold DiagBandE.BoxC
    show K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (mulS K (2 * c) K.zero)))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1) K.zero))) = K.zero
    rw [HeatAsm.mulS_zero K, HeatAsm.mulS_zero K]
    generalize cN K (2 * p + 2) = a; generalize pwR K Q (4 * p + 3) = u; generalize cN K (2 * p + 1) = b; lib_ring
  | T + 1 => by
    show _ = K.add (QBinom.sumN K (fun t => DiagBandE.pairTE K Q p c t) T) (DiagBandE.pairTE K Q p c T)
    rw [← boxC_sum Q p c T]
    unfold DiagBandE.BoxC DiagBandE.pairTE
    show K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (mulS K (2 * c) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) T)
          (wgt K Q (2 * p + 2 + 2 * T) (2 * c))))))
      (K.neg (K.mul (cN K (2 * p + 1)) (mulS K (2 * c + 1)
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) T)
          (wgt K Q (2 * p + 3 + 2 * T) (2 * c + 1)))))) = _
    rw [mulS_add K, mulS_add K]
    generalize mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) T) = P0
    generalize mulS K (2 * c) (wgt K Q (2 * p + 2 + 2 * T) (2 * c)) = P1
    generalize mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) T) = N0
    generalize mulS K (2 * c + 1) (wgt K Q (2 * p + 3 + 2 * T) (2 * c + 1)) = N1
    generalize cN K (2 * p + 2) = a; generalize pwR K Q (4 * p + 3) = u; generalize cN K (2 * p + 1) = b
    lib_ring

theorem in1 (M : R) (X Y : Nat → R) : ∀ T,
    QBinom.sumN K (fun t => K.mul M (K.add (X t) (K.neg (Y t)))) T
      = K.mul M (K.add (QBinom.sumN K X T) (K.neg (QBinom.sumN K Y T)))
  | 0 => by show K.zero = K.mul M (K.add K.zero (K.neg K.zero)); lib_ring
  | T + 1 => by
    show K.add (QBinom.sumN K (fun t => K.mul M (K.add (X t) (K.neg (Y t)))) T) (K.mul M (K.add (X T) (K.neg (Y T))))
      = K.mul M (K.add (K.add (QBinom.sumN K X T) (X T)) (K.neg (K.add (QBinom.sumN K Y T) (Y T))))
    rw [in1 M X Y T]
    generalize QBinom.sumN K X T = a; generalize QBinom.sumN K Y T = b; generalize X T = x; generalize Y T = y
    lib_ring

theorem dbl (M : R) (X Y : Nat → Nat → R) (T : Nat) : ∀ C,
    QBinom.sumN K (fun c => QBinom.sumN K (fun t => K.mul M (K.add (X c t) (K.neg (Y c t)))) T) C
      = K.mul M (K.add (QBinom.sumN K (fun c => QBinom.sumN K (fun t => X c t) T) C)
          (K.neg (QBinom.sumN K (fun c => QBinom.sumN K (fun t => Y c t) T) C)))
  | 0 => by show K.zero = K.mul M (K.add K.zero (K.neg K.zero)); lib_ring
  | C + 1 => by
    show K.add (QBinom.sumN K (fun c => QBinom.sumN K (fun t => K.mul M (K.add (X c t) (K.neg (Y c t)))) T) C)
        (QBinom.sumN K (fun t => K.mul M (K.add (X C t) (K.neg (Y C t)))) T)
      = K.mul M (K.add (K.add (QBinom.sumN K (fun c => QBinom.sumN K (fun t => X c t) T) C)
            (QBinom.sumN K (fun t => X C t) T))
          (K.neg (K.add (QBinom.sumN K (fun c => QBinom.sumN K (fun t => Y c t) T) C)
            (QBinom.sumN K (fun t => Y C t) T))))
    rw [dbl M X Y T C, in1 K M (fun t => X C t) (fun t => Y C t) T]
    generalize QBinom.sumN K (fun c => QBinom.sumN K (fun t => X c t) T) C = a
    generalize QBinom.sumN K (fun c => QBinom.sumN K (fun t => Y c t) T) C = b
    generalize QBinom.sumN K (fun t => X C t) T = x; generalize QBinom.sumN K (fun t => Y C t) T = y
    lib_ring

/-- **the even band sum as Q^{mE p} times a CellPoly difference** -/
theorem bandE_poly (Q : R) (p T : Nat) :
    DiagBandE.BandE K Q p T = K.mul (pwR K Q (mE p)) (CellPoly.Z K Q (pcE p) (peE p) (ncE p) (neE p) (p + 1) (p + 1) T) :=
  (ThetaDup3.sumN_ext_lt K (fun c => DiagBandE.BoxC K Q p c T T)
    (fun c => QBinom.sumN K (fun t => K.mul (pwR K Q (mE p))
      (K.add (K.mul (cN K (pcE p c t)) (pwR K Q (peE p c t))) (K.neg (K.mul (cN K (ncE p c t)) (pwR K Q (neE p c t)))))) T)
    (p + 1) (fun c hc => (boxC_sum K Q p c T).trans (ThetaDup3.sumN_ext_lt K _ _ T
      (fun t _ => termE K Q p c t (Nat.le_of_lt_succ hc))))).trans
  (dbl K (pwR K Q (mE p)) (fun c t => K.mul (cN K (pcE p c t)) (pwR K Q (peE p c t)))
    (fun c t => K.mul (cN K (ncE p c t)) (pwR K Q (neE p c t))) T (p + 1))

end HeadPolyE

#print axioms HeadPolyE.mu_mulS
#print axioms HeadPolyE.key
#print axioms HeadPolyE.termE
#print axioms HeadPolyE.boxC_sum
#print axioms HeadPolyE.in1
#print axioms HeadPolyE.dbl
#print axioms HeadPolyE.bandE_poly
