/-
  lib/ASymOddPrime.lean — T46 shared library (G2681, for agent1 (odd symmetric powers at primes)):
    gOf_one         gOf_{i,r}(1) = 1
    gOf_at_p        gOf_{i,r+1}(p) = comp_{i,2r+3}(p) + gOf_{i+1,r}(p)
    gOf_zero_case   aJ_j(p) = 0 for all j ≥ 1  ⇒  gOf_{i,r}(p) = 0
    gOf_split_dvd   split p:  p | gOf_{i+1,r}(p)
    symO_prime      class number one, every prime split or inert, every r:
                      split p:  a_{Sym^{2r+1} f}(p) ≠ 0   (≡ t^{2r+1} mod p);   inert q and d:  a_{Sym^{2r+1} f}(q) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNPrime

namespace LibASymOddPrime
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibASymNPrime

theorem comp_one (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (i j : Nat) : comp k e i j 1 = 1 := by
  show powZ ((1 : Nat) : Int) i * (aJ k e j 1).1 = 1
  rw [aJ_one' k e j h1d hn]
  show powZ (1 : Int) i * 1 = 1
  rw [powZ_one' i]; rfl

theorem gOf_one (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) : ∀ r i, gOf k e i r 1 = 1
  | 0, i => comp_one k e h1d hn i 1
  | r + 1, i => by
    show dconv intR (comp k e i (2 * (r + 1) + 1)) (gOf k e (i + 1) r) (2 ^ 0) = 1
    rw [dconv_pow intR LibMultUnique.prime2]
    show comp k e i (2 * (r + 1) + 1) (2 ^ 0) * gOf k e (i + 1) r (2 ^ 0) = 1
    rw [Nat.pow_zero, gOf_one k e h1d hn r (i + 1), comp_one k e h1d hn]; rfl

theorem gOf_at_p (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) (r i : Nat) :
    gOf k e i (r + 1) p = comp k e i (2 * (r + 1) + 1) p + gOf k e (i + 1) r p := by
  have e1 : gOf k e i (r + 1) (p ^ 1) =
      cv intR (fun t => comp k e i (2 * (r + 1) + 1) (p ^ t)) (fun t => gOf k e (i + 1) r (p ^ t)) 1 := by
    show dconv intR (comp k e i (2 * (r + 1) + 1)) (gOf k e (i + 1) r) (p ^ 1) = _
    rw [dconv_pow intR hpP]
  rw [pow_one'] at e1
  rw [e1]
  show comp k e i (2 * (r + 1) + 1) (p ^ 0) * gOf k e (i + 1) r (p ^ 1) +
    comp k e i (2 * (r + 1) + 1) (p ^ (0 + 1)) * gOf k e (i + 1) r (p ^ 0) = _
  rw [Nat.pow_zero, Nat.zero_add, pow_one', gOf_one k e h1d hn r (i + 1), comp_one k e h1d hn]
  generalize gOf k e (i + 1) r p = A; generalize comp k e i (2 * (r + 1) + 1) p = B; lib_int

theorem gOf_zero_case (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p)
    (hJ : ∀ j, (aJ k e (j + 1) p).1 = 0) : ∀ r i, gOf k e i r p = 0
  | 0, i => by
    show powZ (p : Int) i * (aJ k e (0 + 1) p).1 = 0
    rw [hJ 0]; generalize powZ (p : Int) i = X; lib_int
  | r + 1, i => by
    rw [gOf_at_p k e h1d hn hpP, gOf_zero_case k e h1d hn hpP hJ r (i + 1)]
    show powZ (p : Int) i * (aJ k e (2 * (r + 1) + 1) p).1 + 0 = 0
    rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by lib_nat, hJ (2 * r + 2)]
    generalize powZ (p : Int) i = X; lib_int

theorem gOf_split_dvd (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) :
    ∀ r i, IDv (p : Int) (gOf k e (i + 1) r p)
  | 0, i => ⟨powZ (p : Int) i * (aJ k e 1 p).1, by
      show (p : Int) * powZ (p : Int) i * (aJ k e 1 p).1 = _
      generalize powZ (p : Int) i = A; generalize (aJ k e 1 p).1 = B; generalize (p : Int) = P; lib_int⟩
  | r + 1, i => by
    rw [gOf_at_p k e h1d hn hpP]
    refine idv_add ⟨powZ (p : Int) i * (aJ k e (2 * (r + 1) + 1) p).1, ?_⟩ (gOf_split_dvd k e h1d hn hpP r (i + 1))
    show (p : Int) * powZ (p : Int) i * (aJ k e (2 * (r + 1) + 1) p).1 = _
    generalize powZ (p : Int) i = A; generalize (aJ k e (2 * (r + 1) + 1) p).1 = B; generalize (p : Int) = P; lib_int

/-- **Odd symmetric powers at split primes are nonzero.** -/
theorem symO_split (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r : Nat) :
    gOf k e 0 r p ≠ 0 := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ
  rw [ea] at hord
  have ht : ¬ p ∣ (2 * x + y).natAbs := fun h => hord (natAbs_idv h)
  -- write the index of the Lucas term as J + 1
  have key : ∀ J, (aJ k e (J + 1) p).1 + 0 = lucas (2 * x + y) (p : Int) (J + 1) := fun J => by
    rw [congrArg Prod.fst (aJ_split k e (J + 1) h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)]
    generalize lucas (2 * x + y) (p : Int) (J + 1) = L; show L + 0 = L; lib_int
  have hval : ∃ J X, gOf k e 0 r p = lucas (2 * x + y) (p : Int) (J + 1) + (p : Int) * X ∧ J = 2 * r := by
    cases r with
    | zero =>
      refine ⟨0, 0, ?_, rfl⟩
      show powZ (p : Int) 0 * (aJ k e (0 + 1) p).1 = _
      rw [← key 0]; generalize (aJ k e (0 + 1) p).1 = A; generalize (p : Int) = P; show 1 * A = A + 0 + P * 0; lib_int
    | succ r =>
      obtain ⟨d, hd⟩ := gOf_split_dvd k e h1d hn hpP r 0
      refine ⟨2 * r + 2, d, ?_, by lib_nat⟩
      rw [gOf_at_p k e h1d hn hpP]
      show powZ (p : Int) 0 * (aJ k e (2 * (r + 1) + 1) p).1 + gOf k e (0 + 1) r p = _
      rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by lib_nat, ← key (2 * r + 2), hd]
      generalize (aJ k e (2 * r + 2 + 1) p).1 = A; generalize (p : Int) = P; show 1 * A + P * d = A + 0 + P * d; lib_int
  obtain ⟨J, X, hv, _⟩ := hval
  rw [hv]
  intro h0
  obtain ⟨c, hc⟩ := LibAFrobCong.lucas_cong (2 * x + y) (p : Int) J
  have hdv : IDv (p : Int) (powZ (2 * x + y) (J + 1)) := ⟨-(c + X), by
    have e3 : powZ (2 * x + y) (J + 1) = (lucas (2 * x + y) (p : Int) (J + 1) + (p : Int) * X) -
        (lucas (2 * x + y) (p : Int) (J + 1) - powZ (2 * x + y) (J + 1)) - (p : Int) * X := by
      generalize lucas (2 * x + y) (p : Int) (J + 1) = L; generalize powZ (2 * x + y) (J + 1) = T
      generalize (p : Int) * X = C; lib_int
    rw [e3, h0, hc]; generalize (p : Int) = P; lib_int⟩
  have h2 := idv_natAbs hdv
  rw [natAbs_powZ] at h2
  exact LibASymCoef.not_dvd_pow hpP.2 hpP.1 ht _ h2

/-- **Odd symmetric powers vanish at inert primes and at d.** -/
theorem symO_inert (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {q : Nat} (hqP : LibPrimePow.Prime q)
    (hI : Inert ((k + 2 : Nat) : Int) q) (r : Nat) : gOf k e 0 r q = 0 :=
  gOf_zero_case k e h1d hn hqP (fun j => by rw [aJ_inert k e (j + 1) q hqP.1 hI]) r 0

theorem symO_d (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (r : Nat) : gOf k e 0 r (e + 1) = 0 :=
  gOf_zero_case k e h1d hn ⟨h1d, prime_of_table h1d hp⟩ (fun j => by
    rw [aJ_ram k e (j + 1) (prime_of_table h1d hp) hK (e + 1)
      ⟨1, by show ((e + 1 : Nat) : Int) = ((e + 1 : Nat) : Int) * 1; lib_int⟩]) r 0

end LibASymOddPrime

#print axioms LibASymOddPrime.comp_one
#print axioms LibASymOddPrime.gOf_one
#print axioms LibASymOddPrime.gOf_at_p
#print axioms LibASymOddPrime.gOf_zero_case
#print axioms LibASymOddPrime.gOf_split_dvd
#print axioms LibASymOddPrime.symO_split
#print axioms LibASymOddPrime.symO_inert
#print axioms LibASymOddPrime.symO_d
