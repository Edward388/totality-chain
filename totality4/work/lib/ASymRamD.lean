/-
  lib/ASymRamD.lean — T46 shared library (G2669, for agent1 (symmetric powers at the ramified prime d)):
    sym2_dpow       a_{Sym² f}(d^m) = μ-pattern(m) · d^m      (1, −d, 0, 0, …)
    sym3_dpow       a_{Sym³ f}(d^{m+1}) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2Inert

namespace LibASymRamD
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert

theorem dpow_idv (e i : Nat) : IDv ((e + 1 : Nat) : Int) (((e + 1) ^ (i + 1) : Nat) : Int) :=
  ⟨(((e + 1) ^ i : Nat) : Int), by
    show (((e + 1) ^ i * (e + 1) : Nat) : Int) = ((e + 1 : Nat) : Int) * (((e + 1) ^ i : Nat) : Int)
    generalize (e + 1) ^ i = X; generalize e + 1 = D
    show ((X * D : Nat) : Int) = ((D * X : Nat) : Int); rw [Nat.mul_comm]⟩

/-- **Sym² at powers of d.** -/
theorem sym2_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (m : Nat) :
    gEf k e 0 1 ((e + 1) ^ m) = poly2 1 0 m * (((e + 1) ^ m : Nat) : Int) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  show dconv intR (comp k e 0 (2 * (0 + 1))) (gEf k e (0 + 1) 0) ((e + 1) ^ m) = _
  rw [dconv_pow intR hdP, cv_head m _ _ (fun i => by
    show powZ (((e + 1) ^ (i + 1) : Nat) : Int) 0 * (aJ k e 2 ((e + 1) ^ (i + 1))).1 = 0
    rw [aJ_ram k e 2 hdP.2 hK _ (dpow_idv e i)]
    show (1 : Int) * 0 = 0; lib_int)]
  show powZ (((e + 1) ^ 0 : Nat) : Int) 0 * (aJ k e 2 ((e + 1) ^ 0)).1 *
    (chiD k e ((e + 1) ^ m) * (((e + 1) ^ m : Nat) : Int) * 1) = _
  rw [Nat.pow_zero, aJ_one' k e 2 h1d hn, LibARamSym.chiD_dpow k e h1d hp hK hn hdP m]
  show (1 : Int) * 1 * (poly2 1 0 m * (((e + 1) ^ m : Nat) : Int) * 1) = _
  generalize poly2 1 0 m = A; generalize (((e + 1) ^ m : Nat) : Int) = B; lib_int

/-- **Sym³ vanishes at d^{m+1}.** -/
theorem sym3_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (m : Nat) :
    sym3c k e ((e + 1) ^ (m + 1)) = 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  rw [sym3c_pow k e hdP, cv_head (m + 1) _ _ (fun i => by
    show (aJ k e 3 (pN (e + 1) (i + 1))).1 = 0
    rw [pN_pow, aJ_ram k e 3 hdP.2 hK _ (dpow_idv e i)])]
  show (aJ k e 3 (pN (e + 1) 0)).1 * (powZ ((e + 1 : Nat) : Int) (m + 1) * aZ k e (pN (e + 1) (m + 1))) = 0
  have hz : aZ k e (pN (e + 1) (m + 1)) = 0 := by
    rw [pN_pow, show (e + 1) ^ (m + 1) = (e + 1) * (e + 1) ^ m by
      show (e + 1) ^ m * (e + 1) = _; exact Nat.mul_comm _ _]
    exact td k e hdP.2 hK _
  rw [hz]
  generalize (aJ k e 3 (pN (e + 1) 0)).1 = X; generalize powZ ((e + 1 : Nat) : Int) (m + 1) = Y; lib_int

end LibASymRamD

#print axioms LibASymRamD.dpow_idv
#print axioms LibASymRamD.sym2_dpow
#print axioms LibASymRamD.sym3_dpow
