/-
  lib/AVPoly.lean — T46 shared library (G2474, for agent1 T48 (Euler factors of the CM newforms)):
  the coefficient at a split prime power is a fixed integer polynomial in aZ(p) and p:
    V             V t p 0 = 1, V t p 1 = t, V t p (m + 2) = t·V t p (m + 1) − p·V t p m
    aZ_one        aZ(1) = 1
    aZ_pow        aZ(p^m) = V (aZ p) p m        (p split, p ≠ d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARat

namespace LibAVPoly
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat

def V (t p : Int) : Nat → Int
  | 0 => 1
  | 1 => t
  | m + 2 => t * V t p (m + 1) - p * V t p m

theorem aZ_one (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) : aZ k e 1 = 1 := by
  show (aS k e 1).1 = 1
  rw [aS_one k e h1 hn]

/-- **aZ(p^m) = V_m(aZ(p), p).** -/
theorem aZ_pow (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    ∀ m, aZ k e (pN p m) = V (aZ k e p) (p : Int) m
  | 0 => aZ_one k e h1 hn
  | 1 => by show aZ k e (p * 1) = aZ k e p; rw [Nat.mul_one]
  | m + 2 => by
    rw [aZ_rec k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m,
      aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ (m + 1), aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m]
    rfl

end LibAVPoly

#print axioms LibAVPoly.aZ_one
#print axioms LibAVPoly.aZ_pow
