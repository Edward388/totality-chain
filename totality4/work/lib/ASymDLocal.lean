/-
  lib/ASymDLocal.lean — T46 shared library (G2698, for agent1 (local factor of every symmetric power at the ramified prime d)):
    symE_d0         a_{Sym^{2r} f}(1) = 1
    powZ_zero_succ  0^(r+1) = 0
    symE_d1         a_{Sym^{2r} f}(d) = (−d)^r
    symE_d2         a_{Sym^{2r} f}(d^(m+2)) = 0
    symO_dpow       a_{Sym^{2r+1} f}(d^(m+1)) = 0
    symE_d1_7, symE_d1_163, symE_d2_7, symE_d2_163
  So L_d(Sym^{2r} f, s) = 1 + (−d)^r d^{−s} (a polynomial of degree one), L_d(Sym^{2r+1} f, s) = 1.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2PosAll

namespace LibASymDLocal
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibASymEvenSupp LibASymOddSupp

theorem symE_d0 (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (r : Nat) : gEf k e 0 r 1 = 1 :=
  LibASymNPrime.gEf_one k e h1d hp hn hK r 0

theorem symE_d1 (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (r : Nat) :
    gEf k e 0 r (e + 1) = powZ (-((e + 1 : Nat) : Int)) r := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have h := gEf_dpow k e h1d hp hn hK r 0 1
  have hc := LibARamSym.chiD_dpow k e h1d hp hK hn hdP 1
  rw [LibASym2Prime.pow_one'] at hc h
  rw [hc, Nat.zero_add] at h
  rw [h]
  show powZ (-1 * ((e + 1 : Nat) : Int)) r = _
  rw [show -1 * ((e + 1 : Nat) : Int) = -((e + 1 : Nat) : Int) by generalize ((e + 1 : Nat) : Int) = D; lib_int]

theorem powZ_zero_succ : ∀ r, powZ (0 : Int) (r + 1) = 0
  | r => by show 0 * powZ (0 : Int) r = 0; generalize powZ (0 : Int) r = X; lib_int

theorem symE_d2 (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (r m : Nat) :
    gEf k e 0 (r + 1) ((e + 1) ^ (m + 2)) = 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  rw [gEf_dpow k e h1d hp hn hK (r + 1) 0 (m + 2), LibARamSym.chiD_dpow k e h1d hp hK hn hdP (m + 2), Nat.zero_add]
  have hz : poly2 1 0 (m + 2) = 0 := by cases m with | zero => rfl | succ m => rfl
  rw [hz]
  rw [show (0 : Int) * (((e + 1) ^ (m + 2) : Nat) : Int) = 0 by generalize (((e + 1) ^ (m + 2) : Nat) : Int) = X; lib_int]
  exact powZ_zero_succ r

theorem symO_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (r m : Nat) : gOf k e 0 r ((e + 1) ^ (m + 1)) = 0 :=
  gOf_dpow k e h1d hp hn hK r 0 m

open LibNormAll in
theorem symE_d1_7 (r : Nat) : gEf 0 6 0 r 7 = powZ (-7) r :=
  symE_d1 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 rfl r

open LibNormAll in
theorem symE_d2_7 (r m : Nat) : gEf 0 6 0 (r + 1) (7 ^ (m + 2)) = 0 :=
  symE_d2 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 rfl r m

theorem symE_d1_163 (r : Nat) : gEf 39 162 0 r 163 = powZ (-163) r :=
  symE_d1 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 rfl r

theorem symE_d2_163 (r m : Nat) : gEf 39 162 0 (r + 1) (163 ^ (m + 2)) = 0 :=
  symE_d2 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 rfl r m

end LibASymDLocal

#print axioms LibASymDLocal.symE_d0
#print axioms LibASymDLocal.symE_d1
#print axioms LibASymDLocal.powZ_zero_succ
#print axioms LibASymDLocal.symE_d2
#print axioms LibASymDLocal.symO_dpow
#print axioms LibASymDLocal.symE_d1_7
#print axioms LibASymDLocal.symE_d2_7
#print axioms LibASymDLocal.symE_d1_163
#print axioms LibASymDLocal.symE_d2_163
