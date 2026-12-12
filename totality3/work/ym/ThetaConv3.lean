/-
  ym/ThetaConv3 — T45, G78m route (f), part 6c(d): the windows of ThetaConv.convE / ThetaConv2.convO as one-variable
  sums.  The window terms depend only on (s, c) = (a + c, c):
      Σ_{a+c=p} uWc a c = Σ_{c ≤ p} uGc p c,      Σ_{a+c=p} uWo a c = Σ_{c ≤ p} uGo p c         (winE, winO)
  uGc s c = [s + c ≤ 2N] w_c (|2s − 2N|² − (2c)²) Y-weight,  uGo s c = [s + c + 1 ≤ 2N] 2 (|2s+1−2N|² − (2c+1)²) Y^{(2c+1)²}.
  Lean 4 core only, no axioms.
-/
import ym.ThetaConv2

namespace ThetaConv3

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2 ThetaDup3 ThetaDup4 ThetaConv ThetaConv2

variable {R : Type} (K : DetChain.CRing R)

def uGc (Q : R) (N s : Nat) : Nat → R
  | 0 => if s ≤ 2 * N then K.add (cN K (dist (s + s) (2 * N) * dist (s + s) (2 * N))) (K.neg (cN K (dist s s * dist s s)))
      else K.zero
  | c + 1 => if s + (c + 1) ≤ 2 * N then
      K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (2 * s) (2 * N) * dist (2 * s) (2 * N)))
        (K.neg (cN K ((2 * (c + 1)) * (2 * (c + 1)))))) (pwR K Q (2 * ((c + 1) * (c + 1)))))
      else K.zero

theorem uWc_eq (Q : R) (N : Nat) : ∀ a c, uWc K Q N a c = uGc K Q N (a + c) c
  | _, 0 => rfl
  | a, c + 1 => by
    show (if a + 2 * (c + 1) ≤ 2 * N then
        K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (a + (a + 2 * (c + 1))) (2 * N) * dist (a + (a + 2 * (c + 1))) (2 * N)))
          (K.neg (cN K (dist a (a + 2 * (c + 1)) * dist a (a + 2 * (c + 1)))))) (pwR K Q (2 * ((c + 1) * (c + 1)))))
        else K.zero)
      = (if a + (c + 1) + (c + 1) ≤ 2 * N then
        K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (2 * (a + (c + 1))) (2 * N) * dist (2 * (a + (c + 1))) (2 * N)))
          (K.neg (cN K ((2 * (c + 1)) * (2 * (c + 1)))))) (pwR K Q (2 * ((c + 1) * (c + 1)))))
        else K.zero)
    rw [dist_left, show a + (a + 2 * (c + 1)) = 2 * (a + (c + 1)) by lib_nat,
      show a + 2 * (c + 1) = a + (c + 1) + (c + 1) by lib_nat]

/-- **even window as a one-variable sum** -/
theorem winE (Q : R) (N p : Nat) :
    anti K (fun a c => uWc K Q N a c) p = QBinom.sumN K (fun c => uGc K Q N p c) (p + 1) :=
  (anti_ext K _ _ (uWc_eq K Q N) p).trans (anti_sc K p (fun s c => uGc K Q N s c))

def uGo (Y : R) (N s c : Nat) : R :=
  if s + c + 1 ≤ 2 * N then
    K.mul (AltDiff.two K) (K.mul (K.add (cN K (dist (2 * s + 1) (2 * N) * dist (2 * s + 1) (2 * N)))
      (K.neg (cN K ((2 * c + 1) * (2 * c + 1))))) (pwR K Y ((2 * c + 1) * (2 * c + 1))))
  else K.zero

theorem uWo_eq (Y : R) (N a c : Nat) : uWo K Y N a c = uGo K Y N (a + c) c := by
  unfold uWo uGo
  have d1 : dist a (a + 2 * c + 1) = 2 * c + 1 := by
    rw [show a + 2 * c + 1 = a + (2 * c + 1) by lib_nat, dist_left]
  rw [d1, show a + (a + 2 * c + 1) = 2 * (a + c) + 1 by lib_nat, show a + 2 * c + 1 = a + c + c + 1 by lib_nat]

/-- **odd window as a one-variable sum** -/
theorem winO (Y : R) (N p : Nat) :
    anti K (fun a c => uWo K Y N a c) p = QBinom.sumN K (fun c => uGo K Y N p c) (p + 1) :=
  (anti_ext K _ _ (uWo_eq K Y N) p).trans (anti_sc K p (fun s c => uGo K Y N s c))

end ThetaConv3

#print axioms ThetaConv3.uWc_eq
#print axioms ThetaConv3.winE
#print axioms ThetaConv3.uWo_eq
#print axioms ThetaConv3.winO
