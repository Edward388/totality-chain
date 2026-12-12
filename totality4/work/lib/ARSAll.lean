/-
  lib/ARSAll.lean — T46 shared library (G2700, for agent1 (Rankin–Selberg identity at every n, including the ramified prime)):
    rsL_dpow    (a² ⋆ ν)(d^a) = ν(d^a)                         (a(d^(t+1)) = 0)
    rs_all_L    (a² ⋆ ν)(d^a m) = ν(d^a) · (Sym² ⋆ id)(m)        (0 < m, d ∤ m)
    rs_all_R    (Sym² ⋆ id)(d^0 m) = (Sym² ⋆ id)(m),  (Sym² ⋆ id)(d^(a+1) m) = 0
    rs_all_L7/163, rs_all_R7/163
  In coefficient form: the d-part of the Rankin–Selberg series is exactly ν on powers of d, while the
  Sym² ⋆ id side is supported on d-free n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymDLocal

namespace LibARSAll
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibARSPos LibARSGlobal LibSqInd LibASym2PosAll

theorem rsL_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (a : Nat) : rsL k e ((e + 1) ^ a) = nu ((e + 1) ^ a) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  show dconv intR (fun n => aZ k e n * aZ k e n) nu ((e + 1) ^ a) = _
  rw [dconv_pow intR hdP, cv_head a _ _ (fun i => by
    show aZ k e ((e + 1) ^ (i + 1)) * aZ k e ((e + 1) ^ (i + 1)) = 0
    rw [show (e + 1) ^ (i + 1) = (e + 1) * (e + 1) ^ i from Nat.mul_comm _ _, td k e hdP.2 hK _]
    show (0 : Int) * 0 = 0; rfl)]
  show aZ k e ((e + 1) ^ 0) * aZ k e ((e + 1) ^ 0) * nu ((e + 1) ^ a) = _
  rw [Nat.pow_zero, aZ_one k e h1d hn]
  generalize nu ((e + 1) ^ a) = X; show 1 * 1 * X = X; lib_int

/-- **Rankin–Selberg at every n: the d-part is ν.** -/
theorem rs_all_L (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (h2 : 2 ≠ e + 1)
    (a m : Nat) (hm : 0 < m) (hd : ¬ (e + 1) ∣ m) : rsL k e ((e + 1) ^ a * m) = nu ((e + 1) ^ a) * rsR k e m := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hc : Cop ((e + 1) ^ a) m := LibPrimePow.cop_pow hdP hd a
  rw [rsL_mult k e hK hM _ m (LibMobiusPow.pw_pos (Nat.succ_pos e) a) hm hc, rsL_dpow k e h1d hp hn hK a,
    LibARSGlobal2.rs_global k e h1d hp hn hpm hK hE hM hMJ hDich h2 m hm hd]
  rfl

theorem rs_all_R (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hMJ : ∀ j, MultJStmt k e j)
    (a m : Nat) (hm : 0 < m) (hd : ¬ (e + 1) ∣ m) :
    rsR k e ((e + 1) ^ (a + 1) * m) = 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hc : Cop ((e + 1) ^ (a + 1)) m := LibPrimePow.cop_pow hdP hd (a + 1)
  show dconv intR (gEf k e 0 1) idN ((e + 1) ^ (a + 1) * m) = 0
  rw [dconv_mult intR _ _ (gEf_mult k e hK hMJ 1 0) idN_mult _ m (LibMobiusPow.pw_pos (Nat.succ_pos e) _) hm hc,
    (sym2_id_dpow k e h1d hp hn hK).2 a]
  generalize dconv intR (gEf k e 0 1) idN m = X; show 0 * X = 0; lib_int

open LibNormAll in
theorem rs_all_L7 (a m : Nat) (hm : 0 < m) (hd : ¬ 7 ∣ m) : rsL 0 6 (7 ^ a * m) = nu (7 ^ a) * rsR 0 6 m :=
  rs_all_L 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7 (by decide) a m hm hd

theorem rs_all_L163 (a m : Nat) (hm : 0 < m) (hd : ¬ 163 ∣ m) : rsL 39 162 (163 ^ a * m) = nu (163 ^ a) * rsR 39 162 m :=
  rs_all_L 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) (by decide) a m hm hd

open LibNormAll in
theorem rs_all_R7 (a m : Nat) (hm : 0 < m) (hd : ¬ 7 ∣ m) : rsR 0 6 (7 ^ (a + 1) * m) = 0 :=
  rs_all_R 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 rfl amultJ7 a m hm hd

theorem rs_all_R163 (a m : Nat) (hm : 0 < m) (hd : ¬ 163 ∣ m) : rsR 39 162 (163 ^ (a + 1) * m) = 0 :=
  rs_all_R 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 rfl amultJ163 a m hm hd

end LibARSAll

#print axioms LibARSAll.rsL_dpow
#print axioms LibARSAll.rs_all_L
#print axioms LibARSAll.rs_all_R
#print axioms LibARSAll.rs_all_L7
#print axioms LibARSAll.rs_all_L163
#print axioms LibARSAll.rs_all_R7
#print axioms LibARSAll.rs_all_R163
