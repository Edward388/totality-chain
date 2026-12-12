/-
  lib/ASymOddRam.lean — T46 shared library (G2654, for agent1 (size of all odd symmetric power coefficients)):
    symO_pp         |gOf_{i,r}(p^m)|² ≤ ((m+1)^(2r+1))² (p^m)^(2i+2r+1)      (induction on r through conv_pp)
    symO_ram        |a_{Sym^{2r+1} f}(n)|² ≤ (τ(n)^(2r+1))² n^(2r+1)   for all n > 0, every r
    symO_ram7, symO_ram163
  Here a_{Sym^{2r+1} f} = gOf k e 0 r (LibASymNG).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNRam

namespace LibASymOddRam
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibARamGen LibASym2Ram LibAConvRam LibASymNE LibASymNG LibAHeckeJ LibAJMult2
  LibHeckeS LibAJRec LibASym3L LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec
  LibAMult LibARat LibAEuler LibAHeckeRel LibFactorStrict LibARSPair2 LibASym3G LibAChi LibASymNRam

/-- **Odd symmetric power coefficients at prime powers.** -/
theorem symO_pp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) :
    ∀ r i m, (gOf k e i r (p ^ m)).natAbs * (gOf k e i r (p ^ m)).natAbs ≤
      (m + 1) ^ (2 * r + 1) * (m + 1) ^ (2 * r + 1) * (p ^ m) ^ (2 * i + 2 * r + 1)
  | 0, i, m => by
    have h := comp_bound k e h1d hp hn hpm hK hE hDich hpP i 1 m
    exact h
  | r + 1, i, m => by
    have h := conv_pp (comp k e i (2 * (r + 1) + 1)) (gOf k e (i + 1) r) 1 (2 * r + 1) (2 * i + (2 * (r + 1) + 1)) hpP
      (fun t => comp_bound k e h1d hp hn hpm hK hE hDich hpP i (2 * (r + 1) + 1) t)
      (fun t => by
        have g := symO_pp k e h1d hp hn hpm hK hE hDich hpP r (i + 1) t
        rw [show 2 * (i + 1) + 2 * r + 1 = 2 * i + (2 * (r + 1) + 1) by lib_nat] at g
        exact g) m
    rw [show 1 + (2 * r + 1) + 1 = 2 * (r + 1) + 1 by lib_nat,
      show 2 * i + (2 * (r + 1) + 1) = 2 * i + 2 * (r + 1) + 1 by lib_nat] at h
    exact h

/-- **Size of the odd symmetric power coefficients.** -/
theorem symO_ram (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (r : Nat) :
    ∀ n, 0 < n → (gOf k e 0 r n).natAbs * (gOf k e 0 r n).natAbs ≤
      (tau n).natAbs ^ (2 * r + 1) * (tau n).natAbs ^ (2 * r + 1) * n ^ (2 * r + 1) :=
  mult_ram (gOf k e 0 r) (2 * r + 1) (2 * r + 1) (gOf_mult k e hK hMJ r 0)
    (fun p m hpP => by
      have h := symO_pp k e h1d hp hn hpm hK hE hDich hpP r 0 m
      rw [show 2 * 0 + 2 * r + 1 = 2 * r + 1 by lib_nat] at h
      exact h)

open LibNormAll in
theorem symO_ram7 (r : Nat) : ∀ n, 0 < n → (gOf 0 6 0 r n).natAbs * (gOf 0 6 0 r n).natAbs ≤
    (tau n).natAbs ^ (2 * r + 1) * (tau n).natAbs ^ (2 * r + 1) * n ^ (2 * r + 1) :=
  symO_ram 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amultJ7 dich7 r

theorem symO_ram163 (r : Nat) : ∀ n, 0 < n → (gOf 39 162 0 r n).natAbs * (gOf 39 162 0 r n).natAbs ≤
    (tau n).natAbs ^ (2 * r + 1) * (tau n).natAbs ^ (2 * r + 1) * n ^ (2 * r + 1) :=
  symO_ram 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) r

end LibASymOddRam

#print axioms LibASymOddRam.symO_pp
#print axioms LibASymOddRam.symO_ram
#print axioms LibASymOddRam.symO_ram7
#print axioms LibASymOddRam.symO_ram163
