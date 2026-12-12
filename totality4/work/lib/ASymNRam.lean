/-
  lib/ASymNRam.lean — T46 shared library (G2642, for agent1 (size of all even symmetric power coefficients)):
    pw_mul2         P^(2i) = P^i P^i,  P^a P^b = P^(a+b)
    lastF_bound     |(χ_d(p^m) p^m)^i|² ≤ (p^m)^(2i)
    comp_bound      |(p^m)^i aJ_j(p^m)|² ≤ (m+1)² (p^m)^(2i+j)
    symN_pp         |gEf_{i,r}(p^m)|² ≤ ((m+1)^(2r))² (p^m)^(2i+2r)        (induction on r through conv_pp)
    symN_ram        |a_{Sym^{2r} f}(n)|² ≤ (τ(n)^(2r))² n^(2r)   for all n > 0, every r
    symN_ram7, symN_ram163
  Here a_{Sym^{2r} f} = gEf k e 0 r (LibASymNE).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AConvRam
import lib.ASymNE

namespace LibASymNRam
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibARamGen LibASym2Ram LibAConvRam LibASymNE LibASymNG LibAHeckeJ LibAJMult2
  LibHeckeS LibAJRec LibASym3L LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec
  LibAMult LibARat LibAEuler LibAHeckeRel LibFactorStrict LibARSPair2 LibASym3G LibAChi

theorem pw_sum (P a b : Nat) : P ^ a * P ^ b = P ^ (a + b) := (LibASym3Ram.pw_add P a b).symm

theorem pw_mul2 (P i : Nat) : P ^ (2 * i) = P ^ i * P ^ i := by
  rw [show 2 * i = i + i by lib_nat]; exact LibASym3Ram.pw_add P i i

theorem lastF_bound (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (i m : Nat) :
    (lastF k e i (p ^ m)).natAbs * (lastF k e i (p ^ m)).natAbs ≤ (m + 1) ^ 0 * (m + 1) ^ 0 * (p ^ m) ^ (2 * i) := by
  show (powZ (chiD k e (p ^ m) * ((p ^ m : Nat) : Int)) i).natAbs * (powZ (chiD k e (p ^ m) * ((p ^ m : Nat) : Int)) i).natAbs ≤ _
  rw [natAbs_powZ, natAbs_mul, pw_mul2]
  have hc : (chiD k e (p ^ m)).natAbs * ((p ^ m : Nat) : Int).natAbs ≤ p ^ m := by
    have h := Nat.mul_le_mul_right (p ^ m) (chiD_abs k e h1d hp hn hpm hK hE hDich hpP m)
    rw [Nat.one_mul] at h; exact h
  have h2 := pow_le_pow_l hc i
  rw [show (m + 1) ^ 0 * (m + 1) ^ 0 * ((p ^ m) ^ i * (p ^ m) ^ i) = (p ^ m) ^ i * (p ^ m) ^ i by
    show 1 * 1 * ((p ^ m) ^ i * (p ^ m) ^ i) = _; rw [Nat.one_mul]]
  exact Nat.mul_le_mul h2 h2

theorem comp_bound (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (i j m : Nat) :
    (comp k e i j (p ^ m)).natAbs * (comp k e i j (p ^ m)).natAbs ≤ (m + 1) ^ 1 * (m + 1) ^ 1 * (p ^ m) ^ (2 * i + j) := by
  show (powZ ((p ^ m : Nat) : Int) i * (aJ k e j (p ^ m)).1).natAbs * (powZ ((p ^ m : Nat) : Int) i * (aJ k e j (p ^ m)).1).natAbs ≤ _
  rw [natAbs_mul, natAbs_powZ]
  have bf := local_bound (fun n => (aJ k e j n).1) j hpP (localJ k e j h1d hp hn hpm hK hE hDich p hpP) m
  have hG : ramGw j (p ^ m) = (m + 1) * (m + 1) * (p ^ m) ^ j := by unfold ramGw; rw [tau_pow hpP m]; rfl
  rw [hG] at bf
  rw [← pw_sum, pw_mul2]
  show ((p ^ m : Nat) : Int).natAbs ^ i * (aJ k e j (p ^ m)).1.natAbs * (((p ^ m : Nat) : Int).natAbs ^ i * (aJ k e j (p ^ m)).1.natAbs) ≤
    1 * (m + 1) * (1 * (m + 1)) * ((p ^ m) ^ i * (p ^ m) ^ i * (p ^ m) ^ j)
  show (p ^ m) ^ i * (aJ k e j (p ^ m)).1.natAbs * ((p ^ m) ^ i * (aJ k e j (p ^ m)).1.natAbs) ≤ _
  generalize (aJ k e j (p ^ m)).1.natAbs = A at bf ⊢
  generalize (p ^ m) ^ i = X
  generalize (p ^ m) ^ j = Y at bf ⊢
  rw [show X * A * (X * A) = X * X * (A * A) by lib_nat,
    show 1 * (m + 1) * (1 * (m + 1)) * (X * X * Y) = X * X * ((m + 1) * (m + 1) * Y) by lib_nat]
  exact Nat.mul_le_mul_left _ bf

/-- **Even symmetric power coefficients at prime powers.** -/
theorem symN_pp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) :
    ∀ r i m, (gEf k e i r (p ^ m)).natAbs * (gEf k e i r (p ^ m)).natAbs ≤
      (m + 1) ^ (2 * r) * (m + 1) ^ (2 * r) * (p ^ m) ^ (2 * i + 2 * r)
  | 0, i, m => lastF_bound k e h1d hp hn hpm hK hE hDich hpP i m
  | r + 1, i, m => by
    have h := conv_pp (comp k e i (2 * (r + 1))) (gEf k e (i + 1) r) 1 (2 * r) (2 * i + 2 * (r + 1)) hpP
      (fun t => comp_bound k e h1d hp hn hpm hK hE hDich hpP i (2 * (r + 1)) t)
      (fun t => by
        have g := symN_pp k e h1d hp hn hpm hK hE hDich hpP r (i + 1) t
        rw [show 2 * (i + 1) + 2 * r = 2 * i + 2 * (r + 1) by lib_nat] at g
        exact g) m
    rw [show 1 + 2 * r + 1 = 2 * (r + 1) by lib_nat] at h
    exact h

/-- **Size of the even symmetric power coefficients.** -/
theorem symN_ram (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (r : Nat) :
    ∀ n, 0 < n → (gEf k e 0 r n).natAbs * (gEf k e 0 r n).natAbs ≤
      (tau n).natAbs ^ (2 * r) * (tau n).natAbs ^ (2 * r) * n ^ (2 * r) :=
  mult_ram (gEf k e 0 r) (2 * r) (2 * r) (gEf_mult k e hK hMJ r 0)
    (fun p m hpP => by
      have h := symN_pp k e h1d hp hn hpm hK hE hDich hpP r 0 m
      rw [show 2 * 0 + 2 * r = 2 * r by lib_nat] at h
      exact h)

open LibNormAll in
theorem symN_ram7 (r : Nat) : ∀ n, 0 < n → (gEf 0 6 0 r n).natAbs * (gEf 0 6 0 r n).natAbs ≤
    (tau n).natAbs ^ (2 * r) * (tau n).natAbs ^ (2 * r) * n ^ (2 * r) :=
  symN_ram 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amultJ7 dich7 r

theorem symN_ram163 (r : Nat) : ∀ n, 0 < n → (gEf 39 162 0 r n).natAbs * (gEf 39 162 0 r n).natAbs ≤
    (tau n).natAbs ^ (2 * r) * (tau n).natAbs ^ (2 * r) * n ^ (2 * r) :=
  symN_ram 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) r

end LibASymNRam

#print axioms LibASymNRam.pw_sum
#print axioms LibASymNRam.pw_mul2
#print axioms LibASymNRam.lastF_bound
#print axioms LibASymNRam.comp_bound
#print axioms LibASymNRam.symN_pp
#print axioms LibASymNRam.symN_ram
#print axioms LibASymNRam.symN_ram7
#print axioms LibASymNRam.symN_ram163
