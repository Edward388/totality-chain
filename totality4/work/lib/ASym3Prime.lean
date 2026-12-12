/-
  lib/ASym3Prime.lean — T46 shared library (G2658, for agent1 (Sym³ coefficients at primes)):
    sym3_at_p       a_{Sym³ f}(p) = p aZ(p) + aJ₃(p)                (sym3c = aJ₃ ⋆ (n aZ(n)) at p)
    sym3_split      split p (t = 2x + y):  a_{Sym³ f}(p) = t (t² − 2p) ≠ 0
    sym3_inert      inert q:               a_{Sym³ f}(q) = 0
    sym3_ram_d      a_{Sym³ f}(d) = 0
    sym3_split7/163, sym3_inert7/163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2Prime

namespace LibASym3Prime
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime

theorem sym3_at_p (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) :
    sym3c k e p = (p : Int) * aZ k e p + (aJ k e 3 p).1 := by
  have e1 := sym3c_pow k e hpP 1
  rw [pow_one'] at e1
  rw [e1]
  show (aJ k e 3 (pN p 0)).1 * (powZ (p : Int) 1 * aZ k e (pN p 1)) +
    (aJ k e 3 (pN p (0 + 1))).1 * (powZ (p : Int) 0 * aZ k e (pN p 0)) = _
  rw [pN_pow, pN_pow, Nat.pow_zero, pow_one', aJ_one' k e 3 h1d hn, aZ_one k e h1d hn]
  show (1 : Int) * ((p : Int) * 1 * aZ k e p) + (aJ k e 3 p).1 * (1 * 1) = _
  generalize aZ k e p = A; generalize (aJ k e 3 p).1 = B; generalize (p : Int) = P; lib_int

theorem sym3_split (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) :
    sym3c k e p = (2 * x + y) * ((2 * x + y) * (2 * x + y) - 2 * (p : Int)) ∧ sym3c k e p ≠ 0 := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hj : (aJ k e 3 p).1 = lucas (2 * x + y) (p : Int) 3 :=
    congrArg Prod.fst (aJ_split k e 3 h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hval : sym3c k e p = (2 * x + y) * ((2 * x + y) * (2 * x + y) - 2 * (p : Int)) := by
    rw [sym3_at_p k e h1d hn hpP, ea, hj]
    show (p : Int) * (2 * x + y) + ((2 * x + y) * ((2 * x + y) * (2 * x + y) - (p : Int) * 2) - (p : Int) * (2 * x + y)) = _
    generalize 2 * x + y = t; generalize (p : Int) = P; lib_int
  refine ⟨hval, ?_⟩
  have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ
  rw [ea] at hord
  have ht : 2 * x + y ≠ 0 := fun h => hord ⟨0, by rw [h]; lib_int⟩
  have hs : (2 * x + y) * (2 * x + y) - 2 * (p : Int) ≠ 0 := fun h => by
    apply hord
    have hsq : IDv (p : Int) ((2 * x + y) * (2 * x + y)) := ⟨2, by
      have e3 : (2 * x + y) * (2 * x + y) = ((2 * x + y) * (2 * x + y) - 2 * (p : Int)) + 2 * (p : Int) := by
        generalize (2 * x + y) * (2 * x + y) = S; generalize (p : Int) = P; lib_int
      rw [e3, h]; generalize (p : Int) = P; lib_int⟩
    cases euclid_int hpP.2 hsq with
    | inl h => exact h
    | inr h => exact h
  rw [hval]
  apply ne_of_nzI
  rw [nzI_mul, nzI_ne _ ht, nzI_ne _ hs]

theorem sym3_inert (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {q : Nat} (hqP : LibPrimePow.Prime q)
    (hI : Inert ((k + 2 : Nat) : Int) q) : sym3c k e q = 0 := by
  rw [sym3_at_p k e h1d hn hqP, aZ_inert k e q hqP.1 hI, aJ_inert k e 3 q hqP.1 hI]
  show (q : Int) * 0 + 0 = 0
  generalize (q : Int) = Q; lib_int

theorem sym3_ram_d (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) : sym3c k e (e + 1) = 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hz : aZ k e (e + 1) = 0 := by
    have h := td k e hdP.2 hK 1
    rw [Nat.mul_one] at h; exact h
  rw [sym3_at_p k e h1d hn hdP, hz,
    aJ_ram k e 3 hdP.2 hK (e + 1) ⟨1, by show ((e + 1 : Nat) : Int) = ((e + 1 : Nat) : Int) * 1; lib_int⟩]
  show ((e + 1 : Nat) : Int) * 0 + 0 = 0
  generalize ((e + 1 : Nat) : Int) = Q; lib_int

open LibNormAll in
theorem sym3_inert7 {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((0 + 2 : Nat) : Int) q) : sym3c 0 6 q = 0 :=
  sym3_inert 0 6 (by decide) (split3 t7).2.1 hqP hI

theorem sym3_inert163 {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((39 + 2 : Nat) : Int) q) : sym3c 39 162 q = 0 :=
  sym3_inert 39 162 (by decide) LibNormFactor.n163 hqP hI

end LibASym3Prime

#print axioms LibASym3Prime.sym3_at_p
#print axioms LibASym3Prime.sym3_split
#print axioms LibASym3Prime.sym3_inert
#print axioms LibASym3Prime.sym3_ram_d
#print axioms LibASym3Prime.sym3_inert7
#print axioms LibASym3Prime.sym3_inert163
