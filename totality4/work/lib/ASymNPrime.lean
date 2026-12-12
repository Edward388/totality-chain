/-
  lib/ASymNPrime.lean — T46 shared library (G2678, for agent1 (all even symmetric powers at primes)):
    powZ_one'       1^i = 1
    gEf_one         gEf_{i,r}(1) = 1
    gEf_at_p        gEf_{i,r+1}(p) = comp_{i,2r+2}(p) + gEf_{i+1,r}(p)
    gEf_zero_case   if aJ_j(p) = 0 (j ≥ 1) and χ_d(p) = −1:  gEf_{i,r}(p) = (−p)^{i+r}
    gEf_split_dvd   split p:  p | gEf_{i+1,r}(p)
    symN_prime_ne   class number one, every prime split or inert, every r:  a_{Sym^{2r} f}(p) ≠ 0 for every prime p
    symN_prime_ne7, symN_prime_ne163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3Supp

namespace LibASymNPrime
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp

theorem powZ_one' : ∀ i, powZ (1 : Int) i = 1
  | 0 => rfl
  | i + 1 => by show 1 * powZ (1 : Int) i = 1; rw [powZ_one' i]; rfl

theorem gEf_one (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) : ∀ r i, gEf k e i r 1 = 1
  | 0, i => by
    show powZ (chiD k e 1 * ((1 : Nat) : Int)) i = 1
    rw [chiD_one k e h1d hp hn hK]; exact powZ_one' i
  | r + 1, i => by
    show dconv intR (comp k e i (2 * (r + 1))) (gEf k e (i + 1) r) (2 ^ 0) = 1
    rw [dconv_pow intR LibMultUnique.prime2]
    show comp k e i (2 * (r + 1)) (2 ^ 0) * gEf k e (i + 1) r (2 ^ 0) = 1
    rw [Nat.pow_zero, gEf_one k e h1d hp hn hK r (i + 1)]
    show powZ ((1 : Nat) : Int) i * (aJ k e (2 * (r + 1)) 1).1 * 1 = 1
    rw [aJ_one' k e _ h1d hn]
    show powZ (1 : Int) i * 1 * 1 = 1
    rw [powZ_one' i]; rfl

theorem gEf_at_p (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (r i : Nat) :
    gEf k e i (r + 1) p = comp k e i (2 * (r + 1)) p + gEf k e (i + 1) r p := by
  have e1 : gEf k e i (r + 1) (p ^ 1) =
      cv intR (fun t => comp k e i (2 * (r + 1)) (p ^ t)) (fun t => gEf k e (i + 1) r (p ^ t)) 1 := by
    show dconv intR (comp k e i (2 * (r + 1))) (gEf k e (i + 1) r) (p ^ 1) = _
    rw [dconv_pow intR hpP]
  rw [pow_one'] at e1
  rw [e1]
  show comp k e i (2 * (r + 1)) (p ^ 0) * gEf k e (i + 1) r (p ^ 1) +
    comp k e i (2 * (r + 1)) (p ^ (0 + 1)) * gEf k e (i + 1) r (p ^ 0) = _
  rw [Nat.pow_zero, Nat.zero_add, pow_one', gEf_one k e h1d hp hn hK r (i + 1)]
  show powZ ((1 : Nat) : Int) i * (aJ k e (2 * (r + 1)) 1).1 * gEf k e (i + 1) r p + comp k e i (2 * (r + 1)) p * 1 = _
  rw [aJ_one' k e _ h1d hn]
  show powZ (1 : Int) i * 1 * gEf k e (i + 1) r p + comp k e i (2 * (r + 1)) p * 1 = _
  rw [powZ_one' i]
  generalize gEf k e (i + 1) r p = A; generalize comp k e i (2 * (r + 1)) p = B; lib_int

theorem gEf_zero_case (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p)
    (hJ : ∀ j, (aJ k e (j + 1) p).1 = 0) (hc : chiD k e p = -1) : ∀ r i, gEf k e i r p = powZ (-(p : Int)) (i + r)
  | 0, i => by
    show powZ (chiD k e p * (p : Int)) i = _
    rw [hc, show (-1 : Int) * (p : Int) = -(p : Int) by generalize (p : Int) = P; lib_int]; rfl
  | r + 1, i => by
    rw [gEf_at_p k e h1d hp hn hK hpP, gEf_zero_case k e h1d hp hn hK hpP hJ hc r (i + 1)]
    show powZ (p : Int) i * (aJ k e (2 * r + 1 + 1) p).1 + _ = _
    rw [hJ (2 * r + 1), show i + 1 + r = i + (r + 1) by lib_nat]
    generalize powZ (-(p : Int)) (i + (r + 1)) = X; generalize powZ (p : Int) i = Y; lib_int

theorem idv_add {P a b : Int} (ha : IDv P a) (hb : IDv P b) : IDv P (a + b) := by
  obtain ⟨c, hc⟩ := ha; obtain ⟨d, hd⟩ := hb
  exact ⟨c + d, by rw [hc, hd]; generalize P = Q; lib_int⟩

theorem gEf_split_dvd (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) :
    ∀ r i, IDv (p : Int) (gEf k e (i + 1) r p)
  | 0, i => ⟨chiD k e p * powZ (chiD k e p * (p : Int)) i, by
      show chiD k e p * (p : Int) * powZ (chiD k e p * (p : Int)) i = _
      generalize chiD k e p = A; generalize powZ (A * (p : Int)) i = B; generalize (p : Int) = P; lib_int⟩
  | r + 1, i => by
    rw [gEf_at_p k e h1d hp hn hK hpP]
    refine idv_add ⟨powZ (p : Int) i * (aJ k e (2 * (r + 1)) p).1, ?_⟩ (gEf_split_dvd k e h1d hp hn hK hpP r (i + 1))
    show (p : Int) * powZ (p : Int) i * (aJ k e (2 * (r + 1)) p).1 = _
    generalize powZ (p : Int) i = A; generalize (aJ k e (2 * (r + 1)) p).1 = B; generalize (p : Int) = P; lib_int

/-- **Even symmetric powers never vanish at primes.** -/
theorem symN_prime_ne (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (r : Nat) : gEf k e 0 r p ≠ 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hz := int_ne_zero hpP.1
  have hzero : (∀ j, (aJ k e (j + 1) p).1 = 0) → chiD k e p = -1 → gEf k e 0 r p ≠ 0 := fun hJ hc => by
    rw [gEf_zero_case k e h1d hp hn hK hpP hJ hc r 0]
    exact powZ_ne_zero hz.2 _
  cases LibPrimePow.dvd_dec (e + 1) p (Nat.succ_pos e) with
  | inl hdp =>
    have hpd : p = e + 1 := by
      cases hpP.2 (e + 1) hdp with
      | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
      | inr h => exact h.symm
    apply hzero
    · intro j
      rw [aJ_ram k e (j + 1) hdP.2 hK p ⟨1, by rw [hpd]; show ((e + 1 : Nat) : Int) = ((e + 1 : Nat) : Int) * 1; lib_int⟩]
    · have h := LibARamSym.chiD_dpow k e h1d hp hK hn hdP 1
      rw [pow_one', ← hpd] at h; rw [h]; rfl
  | inr hndp =>
    have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
    have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
    cases hDich p hpP with
    | inr hI =>
      have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
      apply hzero
      · intro j; rw [aJ_inert k e (j + 1) p hpP.1 hI]
      · have h := chiD_inert k e h1d hp hn hpm hK hpP hI hqd hneg 1
        rw [pow_one'] at h; rw [h]; rfl
    | inl hs =>
      obtain ⟨π, hπ⟩ := hs
      obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
      obtain ⟨x, y⟩ := π'
      cases r with
      | zero =>
        show powZ (chiD k e p * (p : Int)) 0 ≠ 0
        exact fun h => nomatch h
      | succ r =>
        have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n)
        have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n
        rw [ea] at hord
        have ht : ¬ p ∣ (2 * x + y).natAbs := fun h => hord (natAbs_idv h)
        rw [gEf_at_p k e h1d hp hn hK hpP]
        obtain ⟨c, hc⟩ := LibAFrobCong.lucas_cong (2 * x + y) (p : Int) (2 * r + 1)
        obtain ⟨d, hd⟩ := gEf_split_dvd k e h1d hp hn hK hpP r 0
        have hj : (aJ k e (2 * (r + 1)) p).1 = lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) :=
          congrArg Prod.fst (aJ_split k e _ h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n)
        intro h0
        have hdv : IDv (p : Int) (powZ (2 * x + y) (2 * r + 1 + 1)) := ⟨-(c + d), by
          have e0 : comp k e 0 (2 * (r + 1)) p + gEf k e (0 + 1) r p = lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) + gEf k e 1 r p := by
            show powZ ((p : Nat) : Int) 0 * (aJ k e (2 * (r + 1)) p).1 + gEf k e 1 r p = _
            rw [hj]; show 1 * lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) + gEf k e 1 r p = _
            generalize lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) = L; generalize gEf k e 1 r p = G; lib_int
          rw [e0] at h0
          have e3 : powZ (2 * x + y) (2 * r + 1 + 1) = (lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) + gEf k e 1 r p) -
              (lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) - powZ (2 * x + y) (2 * r + 1 + 1)) - gEf k e 1 r p := by
            generalize lucas (2 * x + y) (p : Int) (2 * r + 1 + 1) = L; generalize gEf k e 1 r p = G
            generalize powZ (2 * x + y) (2 * r + 1 + 1) = T; lib_int
          rw [e3, h0, hc]
          have hd' : gEf k e 1 r p = (p : Int) * d := hd
          rw [hd']; generalize (p : Int) = P; lib_int⟩
        have h2 := idv_natAbs hdv
        rw [natAbs_powZ] at h2
        exact LibASymCoef.not_dvd_pow hpP.2 hpP.1 ht _ h2

open LibNormAll in
theorem symN_prime_ne7 {p : Nat} (hpP : LibPrimePow.Prime p) (r : Nat) : gEf 0 6 0 r p ≠ 0 :=
  symN_prime_ne 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 dich7 hpP r

theorem symN_prime_ne163 {p : Nat} (hpP : LibPrimePow.Prime p) (r : Nat) : gEf 39 162 0 r p ≠ 0 :=
  symN_prime_ne 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163
    (dich_Kodd 19 LibRepClassOne.rep163) hpP r

end LibASymNPrime

#print axioms LibASymNPrime.powZ_one'
#print axioms LibASymNPrime.gEf_one
#print axioms LibASymNPrime.gEf_at_p
#print axioms LibASymNPrime.gEf_zero_case
#print axioms LibASymNPrime.idv_add
#print axioms LibASymNPrime.gEf_split_dvd
#print axioms LibASymNPrime.symN_prime_ne
#print axioms LibASymNPrime.symN_prime_ne7
#print axioms LibASymNPrime.symN_prime_ne163
