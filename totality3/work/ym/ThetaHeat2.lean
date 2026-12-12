/-
  ym/ThetaHeat2 — T45, G78m route (f), part 6a: heat Cauchy coefficients of even and odd index through the same
  odd antidiagonal sums plus ϑ₄ corrections.  With C_T = Σ_{j+k=T} 4 q² H_j H_k (H_j = (j+1) q^{j(j+2)}, q = Q²),
  G₁ d = Q^{d²}, G₂ d = d² Q^{d²}, O_m(G) = Σ_{j+k=2m+1} G(|j−k|):
      C_{2m}   + Q^{(2m+2)²} (O_m(G₂) + T_{2m+1}(G₂)) = (2m+2)² Q^{(2m+2)²} (O_m(G₁) + T_{2m+1}(G₁))   (cauchy_even)
      C_{2m+1} + Q^{(2m+3)²}  O_m(G₂)                 = (2m+3)² Q^{(2m+3)²}  O_m(G₁)                    (cauchy_odd)
  T_{2m+1}(G₁) = ϑ₄-type and T_{2m+1}(G₂) = ϑ₄′-type partial sums, small by ThetaBound / ThetaDBound.
  Lean 4 core only, no axioms.
-/
import ym.ThetaDBound

namespace ThetaHeat2

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaHeat

variable {R : Type} (K : DetChain.CRing R)

def G1 (Q : R) (d : Nat) : R := pwR K Q (d * d)
def G2 (Q : R) (d : Nat) : R := K.mul (cN K (d * d)) (pwR K Q (d * d))

/-- C_T = Σ_{j+k=T} 4 q² H_j H_k -/
def CT (Q : R) (T : Nat) : R :=
  anti K (fun j k => K.mul (cN K 4) (K.mul (K.mul (K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2))))
    (K.mul (cN K (k + 1)) (pwR K (K.mul Q Q) (k * (k + 2))))) (pwR K (K.mul Q Q) 2))) T

/-- odd antidiagonal sum O_m(G) -/
def AO (G : Nat → R) (m : Nat) : R := anti K (fun j k => G (dist j k)) (2 * m + 1)

theorem cauchy_even (Q : R) (m : Nat) :
    K.add (CT K Q (2 * m)) (K.mul (pwR K Q ((2 * m + 2) * (2 * m + 2)))
        (K.add (AO K (G2 K Q) m) (AltDiff.tS K (G2 K Q) (2 * m + 1))))
      = K.mul (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K Q ((2 * m + 2) * (2 * m + 2))))
          (K.add (AO K (G1 K Q) m) (AltDiff.tS K (G1 K Q) (2 * m + 1))) := by
  have h := heat_anti K Q (2 * m)
  have p1 : anti K (fun j k => K.mul (cN K (dist j k * dist j k)) (pwR K Q (dist j k * dist j k))) (2 * m)
      = K.add (AO K (G2 K Q) m) (AltDiff.tS K (G2 K Q) (2 * m + 1)) := anti_par K (G2 K Q) m
  have p2 : anti K (fun j k => pwR K Q (dist j k * dist j k)) (2 * m)
      = K.add (AO K (G1 K Q) m) (AltDiff.tS K (G1 K Q) (2 * m + 1)) := anti_par K (G1 K Q) m
  rw [p1, p2] at h
  exact h

theorem cauchy_odd (Q : R) (m : Nat) :
    K.add (CT K Q (2 * m + 1)) (K.mul (pwR K Q ((2 * m + 1 + 2) * (2 * m + 1 + 2))) (AO K (G2 K Q) m))
      = K.mul (K.mul (cN K ((2 * m + 1 + 2) * (2 * m + 1 + 2))) (pwR K Q ((2 * m + 1 + 2) * (2 * m + 1 + 2))))
          (AO K (G1 K Q) m) :=
  heat_anti K Q (2 * m + 1)

end ThetaHeat2

#print axioms ThetaHeat2.cauchy_even
#print axioms ThetaHeat2.cauchy_odd
