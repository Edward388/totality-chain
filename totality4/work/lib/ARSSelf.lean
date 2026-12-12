/-
  lib/ARSSelf.lean — T46 shared library (G2594–G2596, for agent1 (Rankin–Selberg L(f × f) = ζ(s−1) L(Sym² f) / ζ(2s−2), local)):
    v_step4        V_{m+4} = (t² − 2p) V_{m+2} − p² V_m
    sq_step        (1 − pX) · Σ V_m² X^m = Σ V_{2m} X^m           (V_{m+1}² − p V_m² = V_{2m+2}, LibAHeckeRel.v_prod)
    even_inv       (1 − (t² − 2p)X + p²X²) · Σ V_{2m} X^m = 1 + pX
    rs_self        (1 − (t² − 2p)X + p²X²)(1 − pX) · Σ V_m² X^m = 1 + pX
    rs_self_inert  t = 0:  (1 − p²X²) · Σ V_m(0, p)² X^m = 1
    rs_self_local  p prime ≠ d:  the same identity for u_m = aZ(p^m)²   (local factor of f × f)
    rs_self_inert_local  inert q:  (1 − q²X²) · Σ aZ(q^m)² X^m = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3L
import lib.AHeckeRel

namespace LibARSSelf
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibASym3L LibAHeckeRel LibARat LibAEuler
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibInertA LibFactorStrict LibNormSplit

theorem v_step4 (t p : Int) (m : Nat) :
    V t p (m + 4) = (t * t - 2 * p) * V t p (m + 2) - p * p * V t p m := by
  have e2 : V t p (m + 2) = t * V t p (m + 1) - p * V t p m := rfl
  have e3 : V t p (m + 3) = t * V t p (m + 2) - p * V t p (m + 1) := rfl
  have e4 : V t p (m + 4) = t * V t p (m + 3) - p * V t p (m + 2) := rfl
  rw [e4, e3, e2]
  generalize V t p (m + 1) = A
  generalize V t p m = B
  lib_int

def ev (t p : Int) (m : Nat) : Int := V t p (2 * m)

def sq (t p : Int) (m : Nat) : Int := V t p m * V t p m

/-- The numerator 1 + cX. -/
def num (c : Int) : Nat → Int
  | 0 => 1
  | 1 => c
  | _ + 2 => 0

theorem sq_step (t p : Int) : ∀ k, cv intR (poly2 p 0) (sq t p) k = ev t p k
  | 0 => by show 1 * (V t p 0 * V t p 0) = V t p (2 * 0); show 1 * (1 * 1) = (1 : Int); lib_int
  | k + 1 => by
    show 1 * sq t p (k + 1) + cv intR (fun i => poly2 p 0 (i + 1)) (sq t p) k = ev t p (k + 1)
    rw [cv_head k (fun i => poly2 p 0 (i + 1)) (sq t p) (fun i => by cases i <;> rfl)]
    show 1 * (V t p (k + 1) * V t p (k + 1)) + -p * (V t p k * V t p k) = V t p (2 * (k + 1))
    rw [show 2 * (k + 1) = k + k + 2 by lib_nat, ← v_prod t p k k]
    generalize V t p (k + 1) * V t p (k + 1) = A
    generalize V t p k * V t p k = B
    lib_int

theorem even_inv (t p : Int) : ∀ k, cv intR (poly2 (t * t - 2 * p) (p * p)) (ev t p) k = num p k
  | 0 => by show 1 * V t p (2 * 0) = 1; show 1 * (1 : Int) = 1; lib_int
  | 1 => by
    show 1 * V t p (2 * 1) + (-(t * t - 2 * p) * V t p (2 * 0)) = p
    show 1 * (t * t - p * 1) + (-(t * t - 2 * p) * 1) = p
    lib_int
  | k + 2 => by
    show 1 * ev t p (k + 2) + (-(t * t - 2 * p) * ev t p (k + 1) +
      cv intR (fun i => poly2 (t * t - 2 * p) (p * p) (i + 2)) (ev t p) k) = 0
    rw [cv_head k (fun i => poly2 (t * t - 2 * p) (p * p) (i + 2)) (ev t p) (fun _ => rfl)]
    show 1 * V t p (2 * (k + 2)) + (-(t * t - 2 * p) * V t p (2 * (k + 1)) + p * p * V t p (2 * k)) = 0
    rw [show 2 * (k + 2) = 2 * k + 4 by lib_nat, show 2 * (k + 1) = 2 * k + 2 by lib_nat, v_step4]
    generalize V t p (2 * k + 2) = A
    generalize V t p (2 * k) = B
    lib_int

/-- **Local Rankin–Selberg factor of f × f.** -/
theorem rs_self (t p : Int) (k : Nat) :
    cv intR (fun i => cv intR (poly2 (t * t - 2 * p) (p * p)) (poly2 p 0) i) (sq t p) k = num p k := by
  rw [cv_assoc intR k]
  rw [cv_ext intR k _ (poly2 (t * t - 2 * p) (p * p)) _ (ev t p) (fun _ => rfl) (sq_step t p)]
  exact even_inv t p k

/-- **Inert case** (t = 0): Σ V_m(0, p)² X^m = 1 / (1 − p²X²). -/
theorem rs_self_inert (p : Int) : ∀ k, cv intR (poly2 0 (-(p * p))) (sq 0 p) k = dl intR 1 k
  | 0 => by show 1 * (V 0 p 0 * V 0 p 0) = 1; show 1 * (1 * 1) = (1 : Int); lib_int
  | 1 => by show 1 * (V 0 p 1 * V 0 p 1) + (-0 * (V 0 p 0 * V 0 p 0)) = 0; show 1 * (0 * 0) + (-0 * (1 * 1)) = (0 : Int); lib_int
  | k + 2 => by
    show 1 * sq 0 p (k + 2) + (-0 * sq 0 p (k + 1) + cv intR (fun i => poly2 0 (-(p * p)) (i + 2)) (sq 0 p) k) = 0
    rw [cv_head k (fun i => poly2 0 (-(p * p)) (i + 2)) (sq 0 p) (fun _ => rfl)]
    show 1 * ((0 * V 0 p (k + 1) - p * V 0 p k) * (0 * V 0 p (k + 1) - p * V 0 p k)) +
      (-0 * sq 0 p (k + 1) + -(p * p) * (V 0 p k * V 0 p k)) = 0
    generalize V 0 p (k + 1) = A
    generalize V 0 p k = B
    generalize sq 0 p (k + 1) = C
    lib_int

/-- **Local factor of f × f at every prime p ≠ d.** -/
theorem rs_self_local (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (j : Nat) :
    cv intR (fun i => cv intR (poly2 (aZ k e p * aZ k e p - 2 * (p : Int)) ((p : Int) * (p : Int))) (poly2 (p : Int) 0) i)
      (fun m => aZ k e (pN p m) * aZ k e (pN p m)) j = num (p : Int) j := by
  rw [cv_ext intR j _ _ (fun m => aZ k e (pN p m) * aZ k e (pN p m)) (sq (aZ k e p) (p : Int)) (fun _ => rfl)
    (fun m => by show _ = V (aZ k e p) (p : Int) m * V (aZ k e p) (p : Int) m; rw [aZ_pow_all k e h1d hn hE p hq hpd m])]
  exact rs_self _ _ j

/-- **Local factor of f × f at an inert prime.** -/
theorem rs_self_inert_local (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (q : Nat) (hq : LibPrimePow.Prime q) (hqd : q ≠ e + 1) (hI : Inert ((k + 2 : Nat) : Int) q) (j : Nat) :
    cv intR (poly2 0 (-((q : Int) * (q : Int)))) (fun m => aZ k e (pN q m) * aZ k e (pN q m)) j = dl intR 1 j := by
  have h0 : aZ k e q = 0 := aZ_inert k e q hq.1 hI
  rw [cv_ext intR j _ _ (fun m => aZ k e (pN q m) * aZ k e (pN q m)) (sq 0 (q : Int)) (fun _ => rfl)
    (fun m => by show _ = V 0 (q : Int) m * V 0 (q : Int) m; rw [aZ_pow_all k e h1d hn hE q hq hqd m, h0])]
  exact rs_self_inert _ j

end LibARSSelf

#print axioms LibARSSelf.v_step4
#print axioms LibARSSelf.sq_step
#print axioms LibARSSelf.even_inv
#print axioms LibARSSelf.rs_self
#print axioms LibARSSelf.rs_self_inert
#print axioms LibARSSelf.rs_self_local
#print axioms LibARSSelf.rs_self_inert_local
