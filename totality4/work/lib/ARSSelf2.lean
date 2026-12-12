/-
  lib/ARSSelf2.lean — T46 shared library (G2597, for agent1 (L(f × f, s) ζ(2s−2) = ζ(s−1) L(Sym² f, s), local and multiplicativity)):
    swap4          (f ∗ g) ∗ (A ∗ B) = (f ∗ A) ∗ (g ∗ B)
    num_poly       (1 + pX)(1 − pX) = 1 − p²X²
    rs_zeta        (1 − (t² − 2p)X + p²X²)(1 − pX)² · [Σ V_m² X^m · Σ_j p^{2j} X^{2j}] = 1
                   (Σ V_{2j}(0, −p²) X^{2j} = 1/(1 − p²X²) is the local factor of ζ(2s − 2))
    rs_zeta_local  p prime ≠ d:  the same identity for u_m = aZ(p^m)²,
                   i.e. L_p(f × f, s) ζ_p(2s − 2) = L_p(Sym² f, s) ζ_p(s − 1)
    sq_mult        n ↦ aZ(n)² is multiplicative
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSSelf
import lib.ASym3G

namespace LibARSSelf2
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibASym3L LibAHeckeRel LibARat LibAEuler LibARSSelf
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibInertA
  LibFactorStrict LibNormSplit LibDirConv

theorem swap4 (f g A B : Nat → Int) (k : Nat) :
    cv intR (fun i => cv intR f g i) (fun i => cv intR A B i) k = cv intR (fun i => cv intR f A i) (fun i => cv intR g B i) k := by
  rw [cv_assoc intR k f g (fun i => cv intR A B i)]
  rw [cv_ext intR k f f _ (fun i => cv intR A (fun j => cv intR B g j) i) (fun _ => rfl) (fun i => by
    rw [cv_comm intR i g, cv_assoc])]
  rw [← cv_assoc intR k f A (fun j => cv intR B g j)]
  exact cv_ext intR k _ _ _ _ (fun _ => rfl) (fun i => cv_comm intR i B g)

theorem num_shift (c : Int) (g : Nat → Int) (k : Nat) : cv intR (num c) g (k + 1) = g (k + 1) + c * g k := by
  show 1 * g (k + 1) + cv intR (fun i => num c (i + 1)) g k = _
  rw [cv_head k (fun i => num c (i + 1)) g (fun _ => rfl)]
  show 1 * g (k + 1) + c * g k = g (k + 1) + c * g k
  generalize g (k + 1) = A; generalize g k = B; lib_int

theorem num_poly (p : Int) : ∀ k, cv intR (num p) (poly2 p 0) k = poly2 0 (-(p * p)) k
  | 0 => by show 1 * 1 = (1 : Int); lib_int
  | 1 => by rw [num_shift]; show -p + p * 1 = -0; lib_int
  | 2 => by rw [num_shift]; show (0 : Int) + p * -p = -(p * p); lib_int
  | k + 3 => by
    rw [num_shift]
    have h2 : poly2 p 0 (k + 2) = 0 := by cases k <;> rfl
    rw [h2]; show (0 : Int) + p * 0 = 0; lib_int

/-- **f × f times ζ(2s − 2) equals Sym² f times ζ(s − 1)** (local, abstract). -/
theorem rs_zeta (t p : Int) (k : Nat) :
    cv intR (fun i => cv intR (fun i => cv intR (poly2 (t * t - 2 * p) (p * p)) (poly2 p 0) i) (poly2 p 0) i)
      (fun i => cv intR (sq t p) (V 0 (-(p * p))) i) k = dl intR 1 k := by
  rw [swap4]
  rw [cv_ext intR k _ (num p) _ _ (fun i => rs_self t p i) (fun _ => rfl)]
  rw [← cv_assoc intR k]
  rw [cv_ext intR k _ (poly2 0 (-(p * p))) _ _ (num_poly p) (fun _ => rfl)]
  exact inv_V 0 (-(p * p)) k

/-- **Local identity L_p(f × f) ζ_p(2s − 2) = L_p(Sym² f) ζ_p(s − 1)** at every prime p ≠ d. -/
theorem rs_zeta_local (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (j : Nat) :
    cv intR (fun i => cv intR (fun i => cv intR (poly2 (aZ k e p * aZ k e p - 2 * (p : Int)) ((p : Int) * (p : Int)))
        (poly2 (p : Int) 0) i) (poly2 (p : Int) 0) i)
      (fun i => cv intR (fun m => aZ k e (pN p m) * aZ k e (pN p m)) (V 0 (-((p : Int) * (p : Int)))) i) j = dl intR 1 j := by
  rw [cv_ext intR j _ _ _ (fun i => cv intR (sq (aZ k e p) (p : Int)) (V 0 (-((p : Int) * (p : Int)))) i) (fun _ => rfl)
    (fun i => cv_ext intR i _ _ _ _ (fun m => by
      show _ = V (aZ k e p) (p : Int) m * V (aZ k e p) (p : Int) m; rw [aZ_pow_all k e h1d hn hE p hq hpd m]) (fun _ => rfl))]
  exact rs_zeta _ _ j

/-- **n ↦ aZ(n)² is multiplicative.** -/
theorem sq_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM : MultStmt k e) :
    Mult intR (fun n => aZ k e n * aZ k e n) := fun a b ha _ hc => by
  show aZ k e (a * b) * aZ k e (a * b) = (aZ k e a * aZ k e a) * (aZ k e b * aZ k e b)
  rw [aZ_mult k e hK hM a b ha hc]
  generalize aZ k e a = A
  generalize aZ k e b = B
  lib_int

end LibARSSelf2

#print axioms LibARSSelf2.swap4
#print axioms LibARSSelf2.num_shift
#print axioms LibARSSelf2.num_poly
#print axioms LibARSSelf2.rs_zeta
#print axioms LibARSSelf2.rs_zeta_local
#print axioms LibARSSelf2.sq_mult
