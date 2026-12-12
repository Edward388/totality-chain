/-
  lib/ARSPair3.lean — T46 shared library (G2609–G2611, for agent1 (complete Rankin–Selberg L(f₁ × f₂, s) = ζ(2s − 2) Σ a₁(n)a₂(n) n^{−s})):
    numPQ_poly       1 − pqX² = poly2 0 (−pq)
    rs_pair_full     Q ∗ (w ∗ Σ (pq)^j X^{2j}) = δ        (the complete local factor is 1/Q)
    rsP              rsP = (aZ₁ aZ₂) ⋆ ν    (Dirichlet coefficients of L(f₁ × f₂, s))
    rsP_mult         rsP is multiplicative
    rsP_local        p prime, p ≠ d₁, d₂:  Q ∗ rsP(p^·) = δ     (Euler factor of L(f₁ × f₂) at p is 1/Q)
    rs_weil          p prime ≠ d₁, d₂ with every prime split or inert:  |aZ₁(p) aZ₂(p)|² < 16 p²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSPair2
import lib.ARSGlobal

namespace LibARSPair3
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibASym3L LibARSPair LibARSPair2 LibAHeckeRel LibARat LibAEuler LibDirConv
  LibDirConvPow LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult
  LibInertA LibFactorStrict LibNormSplit LibARSGlobal LibSqInd

theorem numPQ_poly (c : Int) : ∀ k, numPQ c k = poly2 0 (-c) k
  | 0 => rfl
  | 1 => by show (0 : Int) = -0; lib_int
  | 2 => rfl
  | _ + 3 => rfl

/-- **The complete local Rankin–Selberg factor is 1/Q.** -/
theorem rs_pair_full (t p s q : Int) (k : Nat) :
    cv intR (poly4 (t * s) (p * (s * s) + q * (t * t) - 2 * (p * q)) (p * q * (t * s)) (p * p * (q * q)))
      (fun i => cv intR (w t p s q) (V 0 (-(p * q))) i) k = dl intR 1 k := by
  rw [← cv_assoc intR k]
  rw [cv_ext intR k _ (poly2 0 (-(p * q))) _ _ (fun i => by rw [rs_pair t p s q i]; exact numPQ_poly _ i) (fun _ => rfl)]
  exact inv_V 0 (-(p * q)) k

def rsP (k1 e1 k2 e2 : Nat) : Nat → Int := dconv intR (fun n => aZ k1 e1 n * aZ k2 e2 n) nu

theorem rsP_mult (k1 e1 k2 e2 : Nat) (hK1 : 4 * ((k1 + 2 : Nat) : Int) - 1 = ((e1 + 1 : Nat) : Int)) (hM1 : MultStmt k1 e1)
    (hK2 : 4 * ((k2 + 2 : Nat) : Int) - 1 = ((e2 + 1 : Nat) : Int)) (hM2 : MultStmt k2 e2) :
    Mult intR (rsP k1 e1 k2 e2) := fun a b ha hb hc =>
  dconv_mult intR _ _ (pair_mult k1 e1 k2 e2 hK1 hM1 hK2 hM2) nu_mult' a b ha hb hc

/-- **Euler factor of L(f₁ × f₂) at a good prime.** -/
theorem rsP_local (k1 e1 k2 e2 : Nat) (h1 : 1 < e1 + 1) (hn1 : negT (e1 + 1) = true) (hE1 : EulerStmt k1 e1)
    (h2 : 1 < e2 + 1) (hn2 : negT (e2 + 1) = true) (hE2 : EulerStmt k2 e2)
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd1 : p ≠ e1 + 1) (hpd2 : p ≠ e2 + 1) (j : Nat) :
    cv intR (poly4 (aZ k1 e1 p * aZ k2 e2 p)
        ((p : Int) * (aZ k2 e2 p * aZ k2 e2 p) + (p : Int) * (aZ k1 e1 p * aZ k1 e1 p) - 2 * ((p : Int) * (p : Int)))
        ((p : Int) * (p : Int) * (aZ k1 e1 p * aZ k2 e2 p)) ((p : Int) * (p : Int) * ((p : Int) * (p : Int))))
      (fun m => rsP k1 e1 k2 e2 (p ^ m)) j = dl intR 1 j := by
  rw [cv_ext intR j _ _ _ (fun i => cv intR (w (aZ k1 e1 p) (p : Int) (aZ k2 e2 p) (p : Int)) (V 0 (-((p : Int) * (p : Int)))) i)
    (fun _ => rfl) (fun m => by
      unfold rsP
      rw [dconv_pow intR hq]
      exact cv_ext intR m _ _ _ _ (fun i => by
        show aZ k1 e1 (p ^ i) * aZ k2 e2 (p ^ i) = V (aZ k1 e1 p) (p : Int) i * V (aZ k2 e2 p) (p : Int) i
        rw [← pN_pow, aZ_pow_all k1 e1 h1 hn1 hE1 p hq hpd1 i, aZ_pow_all k2 e2 h2 hn2 hE2 p hq hpd2 i])
        (fun i => nu_pow hq.2 hq.1 i))]
  exact rs_pair_full _ _ _ _ j

/-- **Weil bound for the Rankin–Selberg coefficient at p.** -/
theorem rs_weil (k1 e1 k2 e2 : Nat) (h1 : 1 < e1 + 1) (hp1 : primeT (e1 + 1) = true) (hn1 : negT (e1 + 1) = true)
    (hpm1 : pmT (e1 + 1) = true) (hK1 : 4 * ((k1 + 2 : Nat) : Int) - 1 = ((e1 + 1 : Nat) : Int)) (hD1 : Dich ((k1 + 2 : Nat) : Int))
    (h2 : 1 < e2 + 1) (hp2 : primeT (e2 + 1) = true) (hn2 : negT (e2 + 1) = true)
    (hpm2 : pmT (e2 + 1) = true) (hK2 : 4 * ((k2 + 2 : Nat) : Int) - 1 = ((e2 + 1 : Nat) : Int)) (hD2 : Dich ((k2 + 2 : Nat) : Int))
    (p : Nat) (hq : LibPrimePow.Prime p) (hpd1 : p ≠ e1 + 1) (hpd2 : p ≠ e2 + 1) :
    (aZ k1 e1 p * aZ k2 e2 p).natAbs * (aZ k1 e1 p * aZ k2 e2 p).natAbs < 16 * (p * p) := by
  have b1 := weil_all k1 e1 h1 hp1 hn1 hpm1 hK1 hD1 p hq hpd1
  have b2 := weil_all k2 e2 h2 hp2 hn2 hpm2 hK2 hD2 p hq hpd2
  rw [natAbs_mul]
  generalize (aZ k1 e1 p).natAbs = A at b1 ⊢
  generalize (aZ k2 e2 p).natAbs = B at b2 ⊢
  have e : A * B * (A * B) = (A * A) * (B * B) := by lib_nat
  have e2 : 16 * (p * p) = (4 * p) * (4 * p) := by lib_nat
  rw [e, e2]
  exact Nat.mul_lt_mul_of_lt_of_le b1 (Nat.le_of_lt b2) (Nat.lt_of_le_of_lt (Nat.zero_le _) b2)

end LibARSPair3

#print axioms LibARSPair3.numPQ_poly
#print axioms LibARSPair3.rs_pair_full
#print axioms LibARSPair3.rsP_mult
#print axioms LibARSPair3.rsP_local
#print axioms LibARSPair3.rs_weil
