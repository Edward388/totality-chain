/-
  lib/ASym2Prime.lean — T46 shared library (G2656, for agent1 (Sym² coefficients at primes)):
    sym2_at_p       a_{Sym² f}(p) = aJ₂(p) + χ_d(p) p      (from the Dirichlet convolution at p)
    sym2_split      split p (π = x + yω):  a_{Sym² f}(p) = t² − p,  t = 2x + y
    sym2_inert      inert q:               a_{Sym² f}(q) = −q
    sym2_ram_d      p = d:                 a_{Sym² f}(d) = −d
    sym2_prime_ne   class number one, every prime split or inert:  a_{Sym² f}(p) ≠ 0 for every prime p
    sym2_prime_ne7, sym2_prime_ne163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJNonVan
import lib.ASym2Ram

namespace LibASym2Prime
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan

theorem pow_one' (p : Nat) : p ^ 1 = p := Nat.one_mul p

theorem sym2_at_p (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) :
    gEf k e 0 1 p = (aJ k e 2 p).1 * chiD k e 1 + chiD k e p * (p : Int) := by
  have e1 : gEf k e 0 1 (p ^ 1) = cv intR (fun i => comp k e 0 2 (p ^ i)) (fun j => lastF k e 1 (p ^ j)) 1 := by
    show dconv intR (comp k e 0 (2 * (0 + 1))) (gEf k e (0 + 1) 0) (p ^ 1) = _
    rw [dconv_pow intR hpP]; rfl
  rw [pow_one'] at e1
  rw [e1]
  show comp k e 0 2 (p ^ 0) * lastF k e 1 (p ^ 1) + comp k e 0 2 (p ^ (0 + 1)) * lastF k e 1 (p ^ 0) = _
  rw [Nat.pow_zero, Nat.zero_add, pow_one']
  show powZ ((1 : Nat) : Int) 0 * (aJ k e 2 1).1 * (chiD k e p * (p : Int) * 1) +
    powZ ((p : Nat) : Int) 0 * (aJ k e 2 p).1 * (chiD k e 1 * ((1 : Nat) : Int) * 1) = _
  rw [aJ_one' k e 2 h1d hn]
  show 1 * 1 * (chiD k e p * (p : Int) * 1) + 1 * (aJ k e 2 p).1 * (chiD k e 1 * 1 * 1) = _
  generalize chiD k e p = A; generalize chiD k e 1 = B; generalize (aJ k e 2 p).1 = C; lib_int

theorem chiD_one (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) : chiD k e 1 = 1 := by
  have h := LibARamSym.chiD_dpow k e h1d hp hK hn ⟨h1d, prime_of_table h1d hp⟩ 0
  rw [Nat.pow_zero] at h; rw [h]; rfl

/-- **Sym² coefficients never vanish at primes.** -/
theorem sym2_prime_ne (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) : gEf k e 0 1 p ≠ 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  rw [sym2_at_p k e h1d hn hpP, chiD_one k e h1d hp hn hK]
  have hz := int_ne_zero hpP.1
  cases LibPrimePow.dvd_dec (e + 1) p (Nat.succ_pos e) with
  | inl hdp =>
    have hpd : p = e + 1 := by
      cases hpP.2 (e + 1) hdp with
      | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
      | inr h => exact h.symm
    have ha : (aJ k e 2 p).1 = 0 := by
      rw [aJ_ram k e 2 hdP.2 hK p ⟨1, by rw [hpd]; show ((e + 1 : Nat) : Int) = ((e + 1 : Nat) : Int) * 1; lib_int⟩]
    have hc : chiD k e p = -1 := by
      have h := LibARamSym.chiD_dpow k e h1d hp hK hn hdP 1
      rw [pow_one', ← hpd] at h; rw [h]; rfl
    rw [ha, hc]
    intro h0
    apply hz.2
    rw [show -(p : Int) = 0 * 1 + -1 * (p : Int) by generalize (p : Int) = X; lib_int]; exact h0
  | inr hndp =>
    have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
    have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
    cases hDich p hpP with
    | inl hs =>
      obtain ⟨π, hπ⟩ := hs
      obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
      obtain ⟨x, y⟩ := π'
      have hj : (aJ k e 2 p).1 = lucas (2 * x + y) (p : Int) 2 :=
        congrArg Prod.fst (aJ_split k e 2 h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n)
      have hc : chiD k e p = 1 := by
        have h := chiD_split k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n 1
        rw [pow_one'] at h; exact h
      have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n)
      have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n
      rw [ea] at hord
      rw [hj, hc]
      intro h0
      apply hord
      have hsq : IDv (p : Int) ((2 * x + y) * (2 * x + y)) := ⟨1, by
        have e2 : lucas (2 * x + y) (p : Int) 2 = (2 * x + y) * (2 * x + y) - (p : Int) * 2 := rfl
        rw [e2] at h0
        have e3 : (2 * x + y) * (2 * x + y) = ((2 * x + y) * (2 * x + y) - (p : Int) * 2) * 1 + 1 * (p : Int) + (p : Int) := by
          generalize (2 * x + y) * (2 * x + y) = S; generalize (p : Int) = P; lib_int
        rw [e3, h0]; generalize (p : Int) = P; lib_int⟩
      cases euclid_int hpP.2 hsq with
      | inl h => exact h
      | inr h => exact h
    | inr hI =>
      have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
      have ha : (aJ k e 2 p).1 = 0 := by rw [aJ_inert k e 2 p hpP.1 hI]
      have hc : chiD k e p = -1 := by
        have h := chiD_inert k e h1d hp hn hpm hK hpP hI hqd hneg 1
        rw [pow_one'] at h; rw [h]; rfl
      rw [ha, hc]
      intro h0
      apply hz.2
      rw [show -(p : Int) = 0 * 1 + -1 * (p : Int) by generalize (p : Int) = X; lib_int]; exact h0

open LibNormAll in
theorem sym2_prime_ne7 {p : Nat} (hpP : LibPrimePow.Prime p) : gEf 0 6 0 1 p ≠ 0 :=
  sym2_prime_ne 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 dich7 hpP

theorem sym2_prime_ne163 {p : Nat} (hpP : LibPrimePow.Prime p) : gEf 39 162 0 1 p ≠ 0 :=
  sym2_prime_ne 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163
    (dich_Kodd 19 LibRepClassOne.rep163) hpP

end LibASym2Prime

#print axioms LibASym2Prime.pow_one'
#print axioms LibASym2Prime.sym2_at_p
#print axioms LibASym2Prime.chiD_one
#print axioms LibASym2Prime.sym2_prime_ne
#print axioms LibASym2Prime.sym2_prime_ne7
#print axioms LibASym2Prime.sym2_prime_ne163
