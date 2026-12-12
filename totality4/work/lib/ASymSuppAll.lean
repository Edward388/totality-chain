/-
  lib/ASymSuppAll.lean — T46 shared library (G2694, for agent1 (closed-form support of every symmetric power)):
    ne_iff_of_nzI   nzI X = nzI Y  ⇒  (X ≠ 0 ↔ Y ≠ 0)
    symE_supp       a_{Sym^{2r+2} f}(d^a m) ≠ 0 ↔ a ≤ 1            (0 < m, d ∤ m)
    symO_supp       a_{Sym^{2r+1} f}(n) ≠ 0 ↔ ρ(n) ≠ 0 ∧ d ∤ n      (n > 0, ρ = 1 ⋆ χ_d)
    symE_supp7/163, symO_supp7/163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymEvenSupp

namespace LibASymSuppAll
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibASymNPrime LibASymOddPrime LibASym3Supp LibASymSplitPow
  LibASymOddSupp LibASymEvenSupp

theorem ne_iff_of_nzI {X Y : Int} (h : nzI X = nzI Y) : X ≠ 0 ↔ Y ≠ 0 :=
  ⟨fun hX => ne_of_nzI Y (by rw [← h]; exact nzI_ne X hX),
   fun hY => ne_of_nzI X (by rw [h]; exact nzI_ne Y hY)⟩

/-- **Closed-form support of every even symmetric power ≥ 2.** -/
theorem symE_supp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (r a m : Nat) (hm : 0 < m) (hd : ¬ (e + 1) ∣ m) :
    gEf k e 0 (r + 1) ((e + 1) ^ a * m) ≠ 0 ↔ a ≤ 1 :=
  Iff.trans (ne_iff_of_nzI (symE_support k e h1d hp hn hpm hK hE hMJ hDich r _
      (Nat.mul_pos (LibMobiusPow.pw_pos (Nat.succ_pos e) a) hm)))
    (sym2_support k e h1d hp hn hpm hK hE hMJ hDich a m hm hd)

/-- **Closed-form support of every odd symmetric power.** -/
theorem symO_supp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (r n : Nat) (hn0 : 0 < n) :
    gOf k e 0 r n ≠ 0 ↔ rho k e n ≠ 0 ∧ ¬ (e + 1) ∣ n := by
  have h1 := ne_iff_of_nzI (nonvanO k e h1d hp hn hpm hK hE hM hMJ hDich r n hn0)
  have h2 := nonvan_iff k e h1d hp hn hpm hK hE hM (hMJ 0) hDich n hn0
  exact ⟨fun h => h2.1 (h1.1 h), fun h => h1.2 (h2.2 h.1 h.2)⟩

open LibNormAll in
theorem symE_supp7 (r a m : Nat) (hm : 0 < m) (hd : ¬ 7 ∣ m) : gEf 0 6 0 (r + 1) (7 ^ a * m) ≠ 0 ↔ a ≤ 1 :=
  symE_supp 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amultJ7 dich7 r a m hm hd

theorem symE_supp163 (r a m : Nat) (hm : 0 < m) (hd : ¬ 163 ∣ m) : gEf 39 162 0 (r + 1) (163 ^ a * m) ≠ 0 ↔ a ≤ 1 :=
  symE_supp 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) r a m hm hd

open LibNormAll in
theorem symO_supp7 (r n : Nat) (hn0 : 0 < n) : gOf 0 6 0 r n ≠ 0 ↔ rho 0 6 n ≠ 0 ∧ ¬ 7 ∣ n :=
  symO_supp 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7 r n hn0

theorem symO_supp163 (r n : Nat) (hn0 : 0 < n) : gOf 39 162 0 r n ≠ 0 ↔ rho 39 162 n ≠ 0 ∧ ¬ 163 ∣ n :=
  symO_supp 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) r n hn0

end LibASymSuppAll

#print axioms LibASymSuppAll.ne_iff_of_nzI
#print axioms LibASymSuppAll.symE_supp
#print axioms LibASymSuppAll.symO_supp
#print axioms LibASymSuppAll.symE_supp7
#print axioms LibASymSuppAll.symE_supp163
#print axioms LibASymSuppAll.symO_supp7
#print axioms LibASymSuppAll.symO_supp163
