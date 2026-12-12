/-
  lib/AVExpQ.lean — T46 shared library (G2551–G2552, for agent1 / agent3 (moments at every prime; Catalan constant term)):
    aZ_moment_all     every prime p ≠ d (split or inert):  aZ(p)ⁿ = Σ_{m ≤ n} bw(n, m) aZ(p^m)
    moment7 … moment163
    inert_moment      q inert, n ≥ 1:  Σ_{m ≤ n} bw(n, m) aZ(q^m) = 0
    bw_catalan        bw(2k, 0) + C(2k, k+1) p^k = C(2k, k) p^k      (constant term = Catalan · p^k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AVExp
import lib.AHeckeRel
import lib.ABallot

namespace LibAVExpQ
open LibInt LibAVPoly LibAWeil LibASU2Exp LibASU2Mom LibAVExp LibARat LibAEuler LibAHeckeRel LibABallot LibAPn
  LibSignTable LibInertA LibAMult LibARec LibFactorStrict

/-- **Moments through Hecke operators at every prime p ≠ d.** -/
theorem aZ_moment_all (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (n : Nat) :
    powZ (aZ k e p) n = sr (fun m => bw (p : Int) n m * aZ k e (pN p m)) (n + 1) := by
  rw [v_expand (aZ k e p) (p : Int) n]
  exact sr_congr _ _ (fun m => by
    show bw (p : Int) n m * V (aZ k e p) (p : Int) m = _
    rw [aZ_pow_all k e h1d hn hE p hq hpd m]) (n + 1)

theorem moment7 (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ 7) (n : Nat) :
    powZ (aZ 0 6 p) n = sr (fun m => bw (p : Int) n m * aZ 0 6 (pN p m)) (n + 1) :=
  aZ_moment_all 0 6 (by decide) (LibNormAll.split3 LibNormAll.t7).2.1 euler7 p hq hpd n
theorem moment163 (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ 163) (n : Nat) :
    powZ (aZ 39 162 p) n = sr (fun m => bw (p : Int) n m * aZ 39 162 (pN p m)) (n + 1) :=
  aZ_moment_all 39 162 (by decide) LibNormFactor.n163 euler163 p hq hpd n

/-- **Inert primes: all positive moments vanish.** -/
theorem inert_moment (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (q : Nat) (hq : LibPrimePow.Prime q) (hqd : q ≠ e + 1) (hI : Inert ((k + 2 : Nat) : Int) q) (n : Nat) :
    sr (fun m => bw (q : Int) (n + 1) m * aZ k e (pN q m)) (n + 2) = 0 := by
  rw [← aZ_moment_all k e h1d hn hE q hq hqd (n + 1), aZ_inert k e q hq.1 hI]
  show (0 : Int) * powZ 0 n = 0
  lib_int

/-- **Constant term of the even moments: Catalan times p^k.** -/
theorem bw_catalan (p : Int) (k : Nat) :
    bw p (2 * k) 0 + (cB (2 * k) (k + 1) : Int) * powZ p k = (cB (2 * k) k : Int) * powZ p k := by
  rw [bw_ballot p (2 * k) 0 k (by lib_nat)]
  have h := haar_catalan k
  have h' : ((ballot (2 * k) 0 + cB (2 * k) (k + 1) : Nat) : Int) = ((cB (2 * k) k : Nat) : Int) := by rw [h]
  have h'' : (ballot (2 * k) 0 : Int) + (cB (2 * k) (k + 1) : Int) = (cB (2 * k) k : Int) := h'
  rw [← h'']
  generalize (ballot (2 * k) 0 : Int) = A
  generalize (cB (2 * k) (k + 1) : Int) = B
  generalize powZ p k = P
  lib_int

end LibAVExpQ

#print axioms LibAVExpQ.aZ_moment_all
#print axioms LibAVExpQ.moment7
#print axioms LibAVExpQ.moment163
#print axioms LibAVExpQ.inert_moment
#print axioms LibAVExpQ.bw_catalan
