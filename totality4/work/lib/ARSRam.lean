/-
  lib/ARSRam.lean — T46 shared library (G2634, for agent1 (size of Rankin–Selberg coefficients)):
    nu_abs        |ν(p^j)| ≤ p^j
    pair_abs      |aZ₁(p^i) aZ₂(p^i)| ≤ (i + 1)² p^i            (every prime)
    rsP_pp        |rsP(p^m)| ≤ (m + 1)³ p^m
    rs_ram        |rsP(n)| ≤ τ(n)³ n   for all n > 0           (rsP = (aZ₁ aZ₂) ⋆ ν, the coefficients of L(f₁ × f₂, s))
    rs_ram_7_163, rs_ram_7_7
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2Ram
import lib.ARSPair3

namespace LibARSRam
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibARamanujan LibDirConv LibDirConvPow
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat LibAEuler
  LibAHeckeRel LibFactorStrict LibARSPair2 LibARSPair3 LibARamGlobal LibARamGen LibASym2Ram LibARSGlobal LibSqInd

theorem nu_abs {p : Nat} (hpP : LibPrimePow.Prime p) (j : Nat) : (nu (p ^ j)).natAbs ≤ p ^ j := by
  rw [nu_pow hpP.2 hpP.1 j]
  apply LibTwoSqUniq.le_of_sq_le
  have h := v0_bound (-((p : Int) * (p : Int))) j
  rw [LibNormPiF.natAbs_neg', natAbs_mul] at h
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  show (p * p) ^ j = p ^ j * p ^ j
  rw [mul_pow']

theorem pair_abs (k1 e1 k2 e2 : Nat)
    (h1 : 1 < e1 + 1) (hp1 : primeT (e1 + 1) = true) (hn1 : negT (e1 + 1) = true) (hpm1 : pmT (e1 + 1) = true)
    (hK1 : 4 * ((k1 + 2 : Nat) : Int) - 1 = ((e1 + 1 : Nat) : Int)) (hE1 : EulerStmt k1 e1) (hD1 : Dich ((k1 + 2 : Nat) : Int))
    (h2 : 1 < e2 + 1) (hp2 : primeT (e2 + 1) = true) (hn2 : negT (e2 + 1) = true) (hpm2 : pmT (e2 + 1) = true)
    (hK2 : 4 * ((k2 + 2 : Nat) : Int) - 1 = ((e2 + 1 : Nat) : Int)) (hE2 : EulerStmt k2 e2) (hD2 : Dich ((k2 + 2 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (i : Nat) :
    (aZ k1 e1 (p ^ i) * aZ k2 e2 (p ^ i)).natAbs ≤ (i + 1) * (i + 1) * p ^ i := by
  have b1 := ram_pp k1 e1 h1 hp1 hn1 hpm1 hK1 hE1 hD1 hpP i
  have b2 := ram_pp k2 e2 h2 hp2 hn2 hpm2 hK2 hE2 hD2 hpP i
  rw [ramG_pow hpP] at b1 b2
  unfold ramF at b1 b2
  rw [natAbs_mul]
  apply LibTwoSqUniq.le_of_sq_le
  have h := Nat.mul_le_mul b1 b2
  rw [show (aZ k1 e1 (p ^ i)).natAbs * (aZ k2 e2 (p ^ i)).natAbs * ((aZ k1 e1 (p ^ i)).natAbs * (aZ k2 e2 (p ^ i)).natAbs) =
    (aZ k1 e1 (p ^ i)).natAbs * (aZ k1 e1 (p ^ i)).natAbs * ((aZ k2 e2 (p ^ i)).natAbs * (aZ k2 e2 (p ^ i)).natAbs) by lib_nat,
    show (i + 1) * (i + 1) * p ^ i * ((i + 1) * (i + 1) * p ^ i) = (i + 1) * (i + 1) * p ^ i * ((i + 1) * (i + 1) * p ^ i) from rfl]
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  lib_nat

def ramG3 (n : Nat) : Nat := (tau n).natAbs * (tau n).natAbs * (tau n).natAbs * n

theorem ramG3_mult : NMult ramG3 := fun a b ha hb hc => by
  unfold ramG3
  rw [tau_mult a b ha hb hc]
  show (tau a * tau b).natAbs * (tau a * tau b).natAbs * (tau a * tau b).natAbs * (a * b) = _
  rw [natAbs_mul]
  generalize (tau a).natAbs = A; generalize (tau b).natAbs = B
  lib_nat

theorem ramG3_pow {p : Nat} (hp : LibPrimePow.Prime p) (k : Nat) : ramG3 (p ^ k) = (k + 1) * (k + 1) * (k + 1) * p ^ k := by
  unfold ramG3; rw [tau_pow hp k]; rfl

theorem rsP_pp (k1 e1 k2 e2 : Nat)
    (h1 : 1 < e1 + 1) (hp1 : primeT (e1 + 1) = true) (hn1 : negT (e1 + 1) = true) (hpm1 : pmT (e1 + 1) = true)
    (hK1 : 4 * ((k1 + 2 : Nat) : Int) - 1 = ((e1 + 1 : Nat) : Int)) (hE1 : EulerStmt k1 e1) (hD1 : Dich ((k1 + 2 : Nat) : Int))
    (h2 : 1 < e2 + 1) (hp2 : primeT (e2 + 1) = true) (hn2 : negT (e2 + 1) = true) (hpm2 : pmT (e2 + 1) = true)
    (hK2 : 4 * ((k2 + 2 : Nat) : Int) - 1 = ((e2 + 1 : Nat) : Int)) (hE2 : EulerStmt k2 e2) (hD2 : Dich ((k2 + 2 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    (rsP k1 e1 k2 e2 (p ^ m)).natAbs ≤ (m + 1) * (m + 1) * (m + 1) * p ^ m := by
  have e1' : rsP k1 e1 k2 e2 (p ^ m) = cv intR (fun i => aZ k1 e1 (p ^ i) * aZ k2 e2 (p ^ i)) (fun j => nu (p ^ j)) m := by
    unfold rsP; rw [dconv_pow intR hpP]
  rw [e1']
  refine Nat.le_trans (cv_abs m _ _) ?_
  have h := cvA_le p m ((m + 1) * (m + 1)) (fun i => aZ k1 e1 (p ^ i) * aZ k2 e2 (p ^ i)) (fun j => nu (p ^ j))
    (fun i hi => Nat.le_trans (pair_abs k1 e1 k2 e2 h1 hp1 hn1 hpm1 hK1 hE1 hD1 h2 hp2 hn2 hpm2 hK2 hE2 hD2 hpP i)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ hi) (Nat.succ_le_succ hi))))
    (fun j _ => nu_abs hpP j)
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  lib_nat

/-- **Size of the Rankin–Selberg coefficients.** -/
theorem rs_ram (k1 e1 k2 e2 : Nat)
    (h1 : 1 < e1 + 1) (hp1 : primeT (e1 + 1) = true) (hn1 : negT (e1 + 1) = true) (hpm1 : pmT (e1 + 1) = true)
    (hK1 : 4 * ((k1 + 2 : Nat) : Int) - 1 = ((e1 + 1 : Nat) : Int)) (hE1 : EulerStmt k1 e1) (hD1 : Dich ((k1 + 2 : Nat) : Int))
    (hM1 : MultStmt k1 e1)
    (h2 : 1 < e2 + 1) (hp2 : primeT (e2 + 1) = true) (hn2 : negT (e2 + 1) = true) (hpm2 : pmT (e2 + 1) = true)
    (hK2 : 4 * ((k2 + 2 : Nat) : Int) - 1 = ((e2 + 1 : Nat) : Int)) (hE2 : EulerStmt k2 e2) (hD2 : Dich ((k2 + 2 : Nat) : Int))
    (hM2 : MultStmt k2 e2) :
    ∀ n, 0 < n → (rsP k1 e1 k2 e2 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * (tau n).natAbs * n := fun n hn0 =>
  mult_dom (fun n => (rsP k1 e1 k2 e2 n).natAbs) ramG3
    (fun x y hx hy hc => by
      show (rsP k1 e1 k2 e2 (x * y)).natAbs = _
      rw [rsP_mult k1 e1 k2 e2 hK1 hM1 hK2 hM2 x y hx hy hc]
      exact natAbs_mul _ _)
    ramG3_mult
    (by
      have h := rsP_pp k1 e1 k2 e2 h1 hp1 hn1 hpm1 hK1 hE1 hD1 h2 hp2 hn2 hpm2 hK2 hE2 hD2 LibMultUnique.prime2 0
      have hG := ramG3_pow LibMultUnique.prime2 0
      rw [Nat.pow_zero] at h hG
      show (rsP k1 e1 k2 e2 1).natAbs ≤ ramG3 1
      rw [hG]; exact h)
    (fun _ j hpP => by
      have h := rsP_pp k1 e1 k2 e2 h1 hp1 hn1 hpm1 hK1 hE1 hD1 h2 hp2 hn2 hpm2 hK2 hE2 hD2 hpP (j + 1)
      show _ ≤ ramG3 _
      rw [ramG3_pow hpP]; exact h) n n (Nat.le_refl n) hn0

open LibNormAll in
theorem rs_ram_7_163 : ∀ n, 0 < n → (rsP 0 6 39 162 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * (tau n).natAbs * n :=
  rs_ram 0 6 39 162 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 dich7 amult7
    (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 (dich_Kodd 19 LibRepClassOne.rep163) amult163

open LibNormAll in
theorem rs_ram_7_7 : ∀ n, 0 < n → (rsP 0 6 0 6 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * (tau n).natAbs * n :=
  rs_ram 0 6 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 dich7 amult7
    (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 dich7 amult7

end LibARSRam

#print axioms LibARSRam.nu_abs
#print axioms LibARSRam.pair_abs
#print axioms LibARSRam.ramG3_mult
#print axioms LibARSRam.ramG3_pow
#print axioms LibARSRam.rsP_pp
#print axioms LibARSRam.rs_ram
#print axioms LibARSRam.rs_ram_7_163
#print axioms LibARSRam.rs_ram_7_7
