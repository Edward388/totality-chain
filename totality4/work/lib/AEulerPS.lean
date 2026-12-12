/-
  lib/AEulerPS.lean — T46 shared library (G2490, for agent1 T48 (the Euler factor as a power series identity)):
  the coefficients of (Σ_m aZ(p^m) X^m) · (1 − aZ(p) X + p X²):
    cf          cf a t p 0 = a 0,  cf a t p 1 = a 1 − t a 0,  cf a t p (m + 2) = a (m + 2) − t a (m + 1) + p a m
    euler_ps    for the six CM forms and every prime p ≠ d:  cf = 1, 0, 0, 0, …
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AEuler

namespace LibAEulerPS
open LibInt LibASum LibARat LibARec LibAVPoly LibAEuler LibAMult

def cf (a : Nat → Int) (t p : Int) : Nat → Int
  | 0 => a 0
  | 1 => a 1 - t * a 0
  | m + 2 => a (m + 2) - t * a (m + 1) + p * a m

/-- **The local Euler factor inverts the prime power series.** -/
theorem euler_ps (k e : Nat) (h1d : 1 < e + 1) (hn : LibSignTable.negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) :
    ∀ n, cf (fun m => aZ k e (pN p m)) (aZ k e p) (p : Int) n = if n = 0 then 1 else 0
  | 0 => aZ_one k e h1d hn
  | 1 => by
    show aZ k e (p * 1) - aZ k e p * aZ k e 1 = 0
    rw [Nat.mul_one, aZ_one k e h1d hn]; lib_int
  | m + 2 => by
    show aZ k e (pN p (m + 2)) - aZ k e p * aZ k e (pN p (m + 1)) + (p : Int) * aZ k e (pN p m) = 0
    rw [hE p m hq hpd]
    generalize aZ k e p * aZ k e (pN p (m + 1)) = A
    generalize (p : Int) * aZ k e (pN p m) = B
    lib_int

theorem ps7 (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ 7) (n : Nat) :
    cf (fun m => aZ 0 6 (pN p m)) (aZ 0 6 p) (p : Int) n = if n = 0 then 1 else 0 :=
  euler_ps 0 6 (by decide) (LibNormAll.split3 LibNormAll.t7).2.1 euler7 p hq hpd n
theorem ps163 (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ 163) (n : Nat) :
    cf (fun m => aZ 39 162 (pN p m)) (aZ 39 162 p) (p : Int) n = if n = 0 then 1 else 0 :=
  euler_ps 39 162 (by decide) LibNormFactor.n163 euler163 p hq hpd n

end LibAEulerPS

#print axioms LibAEulerPS.euler_ps
#print axioms LibAEulerPS.ps7
#print axioms LibAEulerPS.ps163
