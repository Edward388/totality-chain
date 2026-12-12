/-
  lib/ARSGlobal2.lean — T46 shared library (G2599e, for agent1 (L(f × f, s) ζ(2s − 2) = ζ(s − 1) L(Sym² f, s), global away from d)):
    mult_unique_away   multiplicative f, g with f(1) = g(1) agreeing on p^k for all primes p ≠ d agree on every n with d ∤ n
    hneg_of_euler      inert q ≠ d:  aZ(q²) = −q   (from the Euler recursion and aZ(q) = 0)
    rs_global          class number one, every prime split or inert:  (aZ² ⋆ ν)(n) = (Sym² ⋆ id)(n) for all n with d ∤ n
                       (Dirichlet coefficients of L(f × f, s) ζ(2s − 2) and ζ(s − 1) L(Sym² f, s) away from d)
    rs_global7, rs_global163   the instances d = 7, 163
  At d itself the two sides differ because the χ_d of LibAChi has χ_d(d) = μ(d) (see LibARamSym).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSGlobal
import lib.MultUnique
import lib.AQSign

namespace LibARSGlobal2
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibASymNQ LibASym3G LibASymNG LibAChi LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult
  LibASymNE LibARSSelf LibARSSelf2 LibSqInd LibAHeckeRel LibAEuler LibARSGlobal LibNormSplit

/-- **Multiplicative functions agreeing at prime powers away from d agree away from d.** -/
theorem mult_unique_away (d : Nat) (f g : Nat → Int) (hf : Mult intR f) (hg : Mult intR g) (h1 : f 1 = g 1)
    (hpp : ∀ p k, LibPrimePow.Prime p → p ≠ d → f (p ^ (k + 1)) = g (p ^ (k + 1))) :
    ∀ N n, n ≤ N → 0 < n → ¬ d ∣ n → f n = g n
  | 0, n, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hd => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 =>
      have h1' : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) hn
      rw [h1']; exact h1
    | inr h2 =>
      obtain ⟨q, e, m, hq, he, hm, hm0, hlt⟩ := LibMultUnique.split_one h2
      have hc : LibCRTList.cop (q ^ (e + 1)) m := LibPrimePow.cop_pow hq hm (e + 1)
      have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
      have hqd : q ≠ d := fun h => hd ⟨q ^ e * m, by rw [he, ← h]; show q ^ e * q * m = q * (q ^ e * m); lib_nat⟩
      have hmd : ¬ d ∣ m := fun h => hd (LibAMult.dvd_trans' h ⟨q ^ (e + 1), by rw [he]; exact Nat.mul_comm _ _⟩)
      rw [he, hf _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hg _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hpp q e hq hqd,
        mult_unique_away d f g hf hg h1 hpp N m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hm0 hmd]

/-- **aZ(q²) = −q at an inert prime** (from the Euler recursion). -/
theorem hneg_of_euler (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : q ≠ e + 1) :
    aZ k e (q * q) = -(q : Int) := by
  have h := aZ_pow_all k e h1d hn hE q hqP hqd 2
  have h0 : aZ k e q = 0 := aZ_inert k e q hqP.1 hI
  have e2 : pN q 2 = q * q := by show q * (q * 1) = q * q; rw [Nat.mul_one]
  rw [e2] at h
  rw [h]
  show aZ k e q * V (aZ k e q) (q : Int) 1 - (q : Int) * V (aZ k e q) (q : Int) 0 = _
  show aZ k e q * aZ k e q - (q : Int) * 1 = _
  rw [h0]; lib_int

theorem rsL_one (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (hE : EulerStmt k e)
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (hp : primeT (e + 1) = true) (hpm : pmT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hDich : Dich ((k + 2 : Nat) : Int)) (m : Nat) :
    rsL k e (p ^ m) = rsR k e (p ^ m) := by
  have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => by
    have hdv := idv_natAbs h
    cases hpP.2 (e + 1) hdv with
    | inl h' => rw [h'] at h1d; exact Nat.lt_irrefl 1 h1d
    | inr h' => exact hpd h'.symm
  cases hDich p hpP with
  | inl hs =>
    obtain ⟨π, hπ⟩ := hs
    obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
    obtain ⟨x, y⟩ := π'
    exact rs_split k e h1d hp hn hpm hK hE hpP hpd x y hπ'N hπ'n m
  | inr hI =>
    exact rs_inert k e h1d hp hn hpm hK hE hpP hI hqd hpd (hneg_of_euler k e h1d hn hE hpP hI hpd) m

/-- **L(f × f, s) ζ(2s − 2) = ζ(s − 1) L(Sym² f, s) away from d.** -/
theorem rs_global (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (h2 : 2 ≠ e + 1) :
    ∀ n, 0 < n → ¬ (e + 1) ∣ n → rsL k e n = rsR k e n := fun n hn0 hd =>
  mult_unique_away (e + 1) (rsL k e) (rsR k e) (rsL_mult k e hK hM) (rsR_mult k e hK hMJ)
    (rsL_one k e h1d hn hE LibMultUnique.prime2 h2 hp hpm hK hDich 0)
    (fun _ j hpP hpd => rsL_one k e h1d hn hE hpP hpd hp hpm hK hDich (j + 1)) n n (Nat.le_refl n) hn0 hd

open LibNormAll in
theorem rs_global7 : ∀ n, 0 < n → ¬ 7 ∣ n → rsL 0 6 n = rsR 0 6 n :=
  rs_global 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7 (by decide)

theorem rs_global163 : ∀ n, 0 < n → ¬ 163 ∣ n → rsL 39 162 n = rsR 39 162 n :=
  rs_global 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) (by decide)

end LibARSGlobal2

#print axioms LibARSGlobal2.mult_unique_away
#print axioms LibARSGlobal2.hneg_of_euler
#print axioms LibARSGlobal2.rsL_one
#print axioms LibARSGlobal2.rs_global
#print axioms LibARSGlobal2.rs_global7
#print axioms LibARSGlobal2.rs_global163
