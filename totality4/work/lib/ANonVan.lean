/-
  lib/ANonVan.lean — T46 shared library (G2647, for agent1 (lacunarity: where the CM coefficients vanish)):
    rho             ρ = 1 ⋆ χ_d  (number of ideals of norm n), multiplicative
    nzI_pos         0 < n ⇒ nzI n = 1
    nonvan          class number one, every prime split or inert, all n > 0:
                      nzI (aZ(n)) = nzI (ρ(n)) · nzI (cD_d(n)),   i.e.
    nonvan_iff      aZ(n) ≠ 0  ↔  ρ(n) ≠ 0 ∧ d ∤ n
                    (aZ(n) ≠ 0 exactly when n is the norm of an ideal prime to d)
    nonvan7, nonvan163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ANzMult
import lib.AOrdIff
import lib.AHeckeAll
import lib.ASym2Ram

namespace LibANonVan
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn

def rho (k e : Nat) : Nat → Int := dconv intR one1 (chiD k e)

theorem rho_mult (k e : Nat) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hM0 : MultJStmt k e 0) :
    Mult intR (rho k e) := fun a b ha hb hc =>
  dconv_mult intR _ _ one1_mult (chiD_mult k e hK hM0) a b ha hb hc

theorem rho_pow (k e : Nat) {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    rho k e (p ^ m) = cv intR one1 (fun i => chiD k e (p ^ i)) m := by
  unfold rho; rw [dconv_pow intR hpP]; rfl

theorem nzI_pos : ∀ n : Nat, 0 < n → nzI (n : Int) = 1
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

theorem not_dvd_pow {d p : Nat} (hpP : LibPrimePow.Prime p) (hdP : LibPrimePow.Prime d) (hpd : p ≠ d) (j : Nat) :
    ¬ d ∣ p ^ j := fun h => by
  have hnp : ¬ p ∣ d := fun h' => by
    cases hdP.2 p h' with
    | inl h1 => rw [h1] at hpP; exact Nat.lt_irrefl 1 hpP.1
    | inr h1 => exact hpd h1
  have := LibPrimePow.cop_pow hpP hnp j d h ⟨1, (Nat.mul_one d).symm⟩
  rw [this] at hdP; exact Nat.lt_irrefl 1 hdP.1

/-- **Where the CM coefficients vanish.** -/
theorem nonvan (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hM0 : MultJStmt k e 0) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → nzI (aZ k e n) = nzI (rho k e n) * nzI (cD (e + 1) n) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hd0 : 0 < e + 1 := Nat.succ_pos e
  refine mult_eq_nat (fun n => nzI (aZ k e n)) (fun n => nzI (rho k e n) * nzI (cD (e + 1) n))
    (nz_mult (aZ k e) (fun a b ha _ hc => aZ_mult k e hK hM a b ha hc))
    (fun x y hx hy hc => by
      show nzI (rho k e (x * y)) * nzI (cD (e + 1) (x * y)) =
        nzI (rho k e x) * nzI (cD (e + 1) x) * (nzI (rho k e y) * nzI (cD (e + 1) y))
      rw [rho_mult k e hK hM0 x y hx hy hc]
      show nzI (rho k e x * rho k e y) * _ = _
      rw [nzI_mul, cD_mult hdP.2 h1d, nzI_mul]
      generalize nzI (rho k e x) = A; generalize nzI (rho k e y) = B
      generalize nzI (cD (e + 1) x) = C; generalize nzI (cD (e + 1) y) = D
      lib_nat) ?_ ?_
  · show nzI (aZ k e 1) = nzI (rho k e 1) * nzI (cD (e + 1) 1)
    have hr : rho k e 1 = 1 := by
      have h := rho_pow k e hdP 0
      rw [Nat.pow_zero] at h
      rw [h]
      show 1 * chiD k e ((e + 1) ^ 0) = 1
      rw [LibARamSym.chiD_dpow k e h1d hp hK hn hdP 0]; rfl
    have hc1 : ¬ (e + 1) ∣ 1 := fun h => by
      have := LibGcd.dvd_one' h; rw [this] at h1d; exact Nat.lt_irrefl 1 h1d
    rw [aZ_one k e h1d hn, hr, cD_ndvd hc1]; rfl
  · intro p j hpP
    show nzI (aZ k e (p ^ (j + 1))) = nzI (rho k e (p ^ (j + 1))) * nzI (cD (e + 1) (p ^ (j + 1)))
    cases LibPrimePow.dvd_dec (e + 1) p hd0 with
    | inl hdp =>
      have hpd : p = e + 1 := by
        cases hpP.2 (e + 1) hdp with
        | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
        | inr h => exact h.symm
      have hz : aZ k e (p ^ (j + 1)) = 0 := by
        rw [show p ^ (j + 1) = (e + 1) * p ^ j by rw [hpd]; exact Nat.mul_comm _ _]
        exact td k e hdP.2 hK _
      have hc : cD (e + 1) (p ^ (j + 1)) = 0 :=
        cD_dvd hd0 ⟨p ^ j, by rw [hpd]; exact Nat.mul_comm _ _⟩
      rw [hz, hc]; exact (Nat.mul_zero _).symm
    | inr hndp =>
      have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
      have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
      have hc : nzI (cD (e + 1) (p ^ (j + 1))) = 1 := by
        rw [cD_ndvd (not_dvd_pow hpP hdP hpd (j + 1))]
        exact nzI_pos _ (LibMobiusPow.pw_pos (Nat.lt_trans Nat.zero_lt_one hpP.1) _)
      rw [hc, Nat.mul_one, rho_pow k e hpP]
      cases hDich p hpP with
      | inl hs =>
        obtain ⟨π, hπ⟩ := hs
        obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
        obtain ⟨x, y⟩ := π'
        have ha : aZ k e (p ^ (j + 1)) ≠ 0 := by
          rw [← pN_pow]; exact split_ne_zero k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n (j + 1)
        rw [nzI_ne _ ha, cv_ext intR (j + 1) one1 one1 (fun i => chiD k e (p ^ i)) one1 (fun _ => rfl)
          (fun i => chiD_split k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n i), cv_one]
        exact (nzI_pos _ (Nat.succ_pos _)).symm
      | inr hI =>
        have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
        rw [cv_ext intR (j + 1) one1 one1 (fun i => chiD k e (p ^ i)) (powZ (-1)) (fun _ => rfl)
          (fun i => chiD_inert k e h1d hp hn hpm hK hpP hI hqd hneg i)]
        obtain ⟨i, hi⟩ := LibARSGlobal.parity (j + 1)
        have hv := inert_even_ne_zero k e h1d hp hn hpm hK p hpP.1 hI hqd hneg i
        cases hi with
        | inl he =>
          rw [he, (alt_sum i).1, ← pN_pow]
          rw [nzI_ne _ hv.2.1]; rfl
        | inr ho =>
          rw [ho, (alt_sum i).2, ← pN_pow, hv.2.2]

/-- **Support of the CM coefficients.** -/
theorem nonvan_iff (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hM0 : MultJStmt k e 0) (hDich : Dich ((k + 2 : Nat) : Int)) (n : Nat) (hn0 : 0 < n) :
    (aZ k e n ≠ 0 → rho k e n ≠ 0 ∧ ¬ (e + 1) ∣ n) ∧ (rho k e n ≠ 0 → ¬ (e + 1) ∣ n → aZ k e n ≠ 0) := by
  have h := nonvan k e h1d hp hn hpm hK hE hM hM0 hDich n hn0
  refine ⟨fun ha => ?_, fun hr hd => ?_⟩
  · rw [nzI_ne _ ha] at h
    have hr : nzI (rho k e n) = 1 := by
      cases hx : nzI (rho k e n) with
      | zero => rw [hx, Nat.zero_mul] at h; exact absurd h (fun h' => nomatch h')
      | succ t => cases t with
        | zero => rfl
        | succ t =>
          have : ∀ z : Int, nzI z ≤ 1 := fun z => by
            match z with
            | Int.ofNat 0 => exact Nat.zero_le 1
            | Int.ofNat (_ + 1) => exact Nat.le_refl 1
            | Int.negSucc _ => exact Nat.le_refl 1
          have := this (rho k e n); rw [hx] at this
          exact absurd (Nat.le_of_succ_le_succ this) (Nat.not_succ_le_zero t)
    refine ⟨ne_of_nzI _ hr, fun hdn => ?_⟩
    rw [hr, cD_dvd (Nat.succ_pos e) hdn] at h
    exact absurd h (fun h' => nomatch h')
  · rw [nzI_ne _ hr, cD_ndvd hd, nzI_pos n hn0] at h
    exact ne_of_nzI _ h

open LibNormAll in
theorem nonvan7 (n : Nat) (hn0 : 0 < n) :
    (aZ 0 6 n ≠ 0 → rho 0 6 n ≠ 0 ∧ ¬ 7 ∣ n) ∧ (rho 0 6 n ≠ 0 → ¬ 7 ∣ n → aZ 0 6 n ≠ 0) :=
  nonvan_iff 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 (amultJ7 0) dich7 n hn0

theorem nonvan163 (n : Nat) (hn0 : 0 < n) :
    (aZ 39 162 n ≠ 0 → rho 39 162 n ≠ 0 ∧ ¬ 163 ∣ n) ∧ (rho 39 162 n ≠ 0 → ¬ 163 ∣ n → aZ 39 162 n ≠ 0) :=
  nonvan_iff 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163
    (amultJ163 0) (dich_Kodd 19 LibRepClassOne.rep163) n hn0

end LibANonVan

#print axioms LibANonVan.rho_mult
#print axioms LibANonVan.rho_pow
#print axioms LibANonVan.nzI_pos
#print axioms LibANonVan.not_dvd_pow
#print axioms LibANonVan.nonvan
#print axioms LibANonVan.nonvan_iff
#print axioms LibANonVan.nonvan7
#print axioms LibANonVan.nonvan163
