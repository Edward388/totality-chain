/-
  lib/ABound.lean — T46 shared library (G2492, for agent1 T48 (size of the CM coefficients, exactly)):
    normV          V_{m+1}² − t V_{m+1} V_m + p V_m² = p^{m+1}                    (the norm of π^{m+1})
    four_normV     (2 V_{m+1} − t V_m)² + (4p − t²) V_m² = 4 p^{m+1}
    aZ_norm        p split, p = N(x, y):  (2 aZ(p^{m+1}) − aZ(p) aZ(p^m))² + d y² aZ(p^m)² = 4 p^{m+1}
    natAbs_powZ    |a^m| = |a|^m
    aZ_bound       d |y|² |aZ(p^m)|² ≤ 4 p^{m+1}                                   (Nat form)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AWeil

namespace LibABound
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibARat
  LibAVPoly LibAWeil

theorem normV (t p : Int) : ∀ m, V t p (m + 1) * V t p (m + 1) - t * V t p (m + 1) * V t p m + p * (V t p m * V t p m)
    = powZ p (m + 1)
  | 0 => by show t * t - t * t * 1 + p * (1 * 1) = p * 1; lib_int
  | m + 1 => by
    have ih := normV t p m
    show V t p (m + 2) * V t p (m + 2) - t * V t p (m + 2) * V t p (m + 1) + p * (V t p (m + 1) * V t p (m + 1))
      = p * powZ p (m + 1)
    rw [← ih]
    have e : V t p (m + 2) = t * V t p (m + 1) - p * V t p m := rfl
    rw [e]
    generalize V t p (m + 1) = A
    generalize V t p m = B
    lib_int

theorem four_normV (t p : Int) (m : Nat) :
    (2 * V t p (m + 1) - t * V t p m) * (2 * V t p (m + 1) - t * V t p m) + (4 * p - t * t) * (V t p m * V t p m)
      = 4 * powZ p (m + 1) := by
  rw [← normV t p m]
  generalize V t p (m + 1) = A
  generalize V t p m = B
  lib_int

/-- **Exact norm identity for the prime power coefficients.** -/
theorem aZ_norm (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    (2 * aZ k e (pN p (m + 1)) - aZ k e p * aZ k e (pN p m)) * (2 * aZ k e (pN p (m + 1)) - aZ k e p * aZ k e (pN p m))
      + ((e + 1 : Nat) : Int) * (y * y) * (aZ k e (pN p m) * aZ k e (pN p m)) = 4 * powZ (p : Int) (m + 1) := by
  have hr := ramanujan k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  have hv := aZ_pow k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ
  have hd : ((e + 1 : Nat) : Int) * (y * y) = 4 * (p : Int) - aZ k e p * aZ k e p := by rw [← hr]; lib_int
  rw [hd, hv (m + 1), hv m]
  exact four_normV _ _ m

theorem natAbs_powZ (a : Int) : ∀ m, (powZ a m).natAbs = a.natAbs ^ m
  | 0 => rfl
  | m + 1 => by
    show (a * powZ a m).natAbs = a.natAbs ^ m * a.natAbs
    rw [natAbs_mul, natAbs_powZ a m]; exact Nat.mul_comm _ _

/-- **Size bound** (Nat form): d |y|² |aZ(p^m)|² ≤ 4 p^{m+1}. -/
theorem aZ_bound (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    (e + 1) * (y.natAbs * y.natAbs) * ((aZ k e (pN p m)).natAbs * (aZ k e (pN p m)).natAbs) ≤ 4 * p ^ (m + 1) := by
  have h := aZ_norm k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ m
  generalize 2 * aZ k e (pN p (m + 1)) - aZ k e p * aZ k e (pN p m) = U at h
  generalize aZ k e (pN p m) = W at h ⊢
  have eN : U.natAbs * U.natAbs + (e + 1) * (y.natAbs * y.natAbs) * (W.natAbs * W.natAbs) = 4 * p ^ (m + 1) := by
    apply Int.ofNat.inj
    have e1 : ((U.natAbs * U.natAbs : Nat) : Int) = U * U := Int.natAbs_mul_self
    have e2 : ((y.natAbs * y.natAbs : Nat) : Int) = y * y := Int.natAbs_mul_self
    have e3 : ((W.natAbs * W.natAbs : Nat) : Int) = W * W := Int.natAbs_mul_self
    have e4 : ((p ^ (m + 1) : Nat) : Int) = powZ (p : Int) (m + 1) := by
      have hnn : ∀ j, powZ (p : Int) j = ((p ^ j : Nat) : Int) := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => show (p : Int) * powZ (p : Int) j = ((p ^ j * p : Nat) : Int); rw [ih]; show _ = ((p ^ j : Nat) : Int) * (p : Int); lib_int
      exact (hnn (m + 1)).symm
    show ((U.natAbs * U.natAbs : Nat) : Int) + ((e + 1 : Nat) : Int) * ((y.natAbs * y.natAbs : Nat) : Int) *
      ((W.natAbs * W.natAbs : Nat) : Int) = (4 : Int) * ((p ^ (m + 1) : Nat) : Int)
    rw [e1, e2, e3, e4, ← h]
  rw [← eN]
  exact Nat.le_add_left _ _

end LibABound

#print axioms LibABound.normV
#print axioms LibABound.four_normV
#print axioms LibABound.aZ_norm
#print axioms LibABound.natAbs_powZ
#print axioms LibABound.aZ_bound
