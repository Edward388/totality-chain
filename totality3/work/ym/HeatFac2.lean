/-
  ym/HeatFac2 — T45, G78m route (f), part 6d(d): the even heat-product coefficient as (outer tail × window) plus
  the truncation extra:
    4 q² c_{2p} = A·W₀ − B·W₂ + X,
    A = Σ_{t≤r} M_t² Q^{M_t²},  B = Σ_{t≤r} Q^{M_t²},  M_t = 2p+2+2t,
    W₀ = Σ_{c≤p} μ_{2c} Q^{(2c)²},  W₂ = Σ_{c≤p} μ_{2c} (2c)² Q^{(2c)²},
    X = Σ_{c≤p} μ_{2c} Σ_{t<p−c} wgt(M_{r+1+t}, 2c)   (the terms the truncation L = 2p+1+r keeps beyond t = r).
  Lean 4 core only, no axioms.
-/
import ym.HeatAsmO

namespace HeatFac2

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatAsm HeatFac MigdalCone

variable {R : Type} (K : DetChain.CRing R)

def mu : Nat → R
  | 0 => K.one
  | _ + 1 => K.add K.one K.one

theorem mulS_mu : ∀ D S, mulS K D S = K.mul (mu K D) S
  | 0, S => by show S = K.mul K.one S; lib_ring
  | _ + 1, S => by show K.add S S = K.mul (K.add K.one K.one) S; lib_ring

def Mt (p t : Nat) : Nat := 2 * p + 2 + 2 * t

def Aout (Q : R) (p T : Nat) : R := QBinom.sumN K (fun t => K.mul (cN K (Mt p t * Mt p t)) (pwR K Q (Mt p t * Mt p t))) T
def Bout (Q : R) (p T : Nat) : R := QBinom.sumN K (fun t => pwR K Q (Mt p t * Mt p t)) T
def W0 (Q : R) (p : Nat) : R := QBinom.sumN K (fun c => K.mul (mu K (2 * c)) (pwR K Q (2 * c * (2 * c)))) (p + 1)
def W2 (Q : R) (p : Nat) : R :=
  QBinom.sumN K (fun c => K.mul (mu K (2 * c)) (K.mul (cN K (2 * c * (2 * c))) (pwR K Q (2 * c * (2 * c))))) (p + 1)
def Xtr (Q : R) (p r : Nat) : R :=
  QBinom.sumN K (fun c => K.mul (mu K (2 * c))
    (QBinom.sumN K (fun t => wgt K Q (Mt p (r + 1 + t)) (2 * c)) (p - c))) (p + 1)

/-- **even n: tail × window + truncation extra** -/
theorem cgc_even_fac (Q : R) (p r : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * p + 1 + r)) (hl K Q (2 * p + 1 + r)) (2 * p)) (pwR K (K.mul Q Q) 2))
      = K.add (K.add (K.mul (Aout K Q p (r + 1)) (W0 K Q p)) (K.neg (K.mul (Bout K Q p (r + 1)) (W2 K Q p))))
          (Xtr K Q p r) := by
  rw [cgc_even]
  rw [QBinom.sumN_ext K _ (fun c => K.add
      (K.mul (mu K (2 * c)) (QBinom.sumN K (fun t => K.mul (K.add (cN K (Mt p t * Mt p t)) (K.neg (cN K (2 * c * (2 * c)))))
        (K.mul (pwR K Q (Mt p t * Mt p t)) (pwR K Q (2 * c * (2 * c))))) (r + 1)))
      (K.mul (mu K (2 * c)) (QBinom.sumN K (fun i => wgt K Q (2 * p + 2 + 2 * (r + 1 + i)) (2 * c)) (p - c))))
      (fun c => by
        rw [mulS_mu, ThetaDup4.sumN_split]
        rw [QBinom.sumN_ext K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c))
          (fun t => K.mul (K.add (cN K (Mt p t * Mt p t)) (K.neg (cN K (2 * c * (2 * c)))))
            (K.mul (pwR K Q (Mt p t * Mt p t)) (pwR K Q (2 * c * (2 * c))))) (fun t => wgt_sep K Q _ _) (r + 1)]
        generalize QBinom.sumN K (fun t => K.mul (K.add (cN K (Mt p t * Mt p t)) (K.neg (cN K (2 * c * (2 * c)))))
            (K.mul (pwR K Q (Mt p t * Mt p t)) (pwR K Q (2 * c * (2 * c))))) (r + 1) = Z
        generalize QBinom.sumN K (fun i => wgt K Q (2 * p + 2 + 2 * (r + 1 + i)) (2 * c)) (p - c) = Y
        generalize mu K (2 * c) = a
        lib_ring) (p + 1),
    QBinom.sumN_add, fac]
  rfl

end HeatFac2

#print axioms HeatFac2.mulS_mu
#print axioms HeatFac2.cgc_even_fac
