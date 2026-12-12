/-
  lib/ARhoBound.lean — T46 shared library (G2662, for agent1 (ideal counting function of the CM field)):
    rho_split       split p:   ρ(p^m) = m + 1
    rho_inert       inert q:   ρ(q^{2i}) = 1,  ρ(q^{2i+1}) = 0
    rho_dpow        ρ(d^0) = 1, ρ(d^{m+1}) = 0          (here χ_d(d) = −1 as built, so ρ vanishes at d)
    rho_local       every prime power:  ρ(p^m) = N with N ≤ m + 1  (N : Nat)
    rho_nn          ρ(n) = |ρ(n)|  (ρ ≥ 0)
    rho_le_tau      |ρ(n)| ≤ τ(n)
    rho_nn7/163, rho_le_tau7/163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3Prime

namespace LibARhoBound
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L

theorem rho_split (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    rho k e (p ^ m) = ((m + 1 : Nat) : Int) := by
  rw [rho_pow k e hpP, cv_ext intR m one1 one1 (fun i => chiD k e (p ^ i)) one1 (fun _ => rfl)
    (fun i => chiD_split k e h1d hp hn hpm hK hpP hpd x y hxy hπ i), cv_one]

theorem rho_inert (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (i : Nat) :
    rho k e (q ^ (2 * i)) = 1 ∧ rho k e (q ^ (2 * i + 1)) = 0 := by
  have hc : ∀ m, rho k e (q ^ m) = cv intR one1 (powZ (-1)) m := fun m => by
    rw [rho_pow k e hqP, cv_ext intR m one1 one1 (fun t => chiD k e (q ^ t)) (powZ (-1)) (fun _ => rfl)
      (fun t => chiD_inert k e h1d hp hn hpm hK hqP hI hqd hneg t)]
  rw [hc, hc]; exact alt_sum i

theorem mu_partial : ∀ m, cv intR one1 (poly2 1 0) (m + 1) = 0
  | 0 => rfl
  | m + 1 => by
    rw [cv_one_left, mu_partial m]
    show poly2 1 0 (m + 2) + 0 = 0
    match m with
    | 0 => rfl
    | _ + 1 => rfl

theorem rho_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) :
    rho k e ((e + 1) ^ 0) = 1 ∧ ∀ m, rho k e ((e + 1) ^ (m + 1)) = 0 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hc : ∀ m, rho k e ((e + 1) ^ m) = cv intR one1 (poly2 1 0) m := fun m => by
    rw [rho_pow k e hdP, cv_ext intR m one1 one1 (fun t => chiD k e ((e + 1) ^ t)) (poly2 1 0) (fun _ => rfl)
      (fun t => LibARamSym.chiD_dpow k e h1d hp hK hn hdP t)]
  have hz := mu_partial
  refine ⟨by rw [hc]; rfl, fun m => by rw [hc]; exact hz m⟩

theorem rho_local (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    ∃ M : Nat, rho k e (p ^ m) = (M : Int) ∧ M ≤ m + 1 := by
  cases LibPrimePow.dvd_dec (e + 1) p (Nat.succ_pos e) with
  | inl hdp =>
    have hpd : p = e + 1 := by
      cases hpP.2 (e + 1) hdp with
      | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
      | inr h => exact h.symm
    rw [hpd]
    obtain ⟨h0, hs⟩ := rho_dpow k e h1d hp hn hK
    cases m with
    | zero => exact ⟨1, h0, Nat.le_refl 1⟩
    | succ m => exact ⟨0, hs m, Nat.zero_le _⟩
  | inr hndp =>
    have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
    have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
    cases hDich p hpP with
    | inl hs =>
      obtain ⟨π, hπ⟩ := hs
      obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
      obtain ⟨x, y⟩ := π'
      exact ⟨m + 1, rho_split k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n m, Nat.le_refl _⟩
    | inr hI =>
      have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
      obtain ⟨i, hi⟩ := LibARSGlobal.parity m
      have hr := rho_inert k e h1d hp hn hpm hK hpP hI hqd hneg i
      cases hi with
      | inl he => rw [he]; exact ⟨1, hr.1, Nat.succ_le_succ (Nat.zero_le _)⟩
      | inr ho => rw [ho]; exact ⟨0, hr.2, Nat.zero_le _⟩

/-- **ρ is nonnegative.** -/
theorem rho_nn (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM0 : MultJStmt k e 0) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → rho k e n = (((rho k e n).natAbs : Nat) : Int) := fun n hn0 =>
  LibMultUnique.mult_unique intR (rho k e) (fun n => (((rho k e n).natAbs : Nat) : Int)) (rho_mult k e hK hM0)
    (fun a b ha hb hc => by
      show (((rho k e (a * b)).natAbs : Nat) : Int) = (((rho k e a).natAbs : Nat) : Int) * (((rho k e b).natAbs : Nat) : Int)
      rw [rho_mult k e hK hM0 a b ha hb hc]
      show (((rho k e a * rho k e b).natAbs : Nat) : Int) = _
      rw [natAbs_mul]; rfl)
    (fun p j hpP => by
      obtain ⟨M, hM, _⟩ := rho_local k e h1d hp hn hpm hK hE hDich hpP j
      show rho k e (p ^ j) = (((rho k e (p ^ j)).natAbs : Nat) : Int)
      rw [hM]; rfl) n n (Nat.le_refl n) hn0

/-- **ρ ≤ τ.** -/
theorem rho_le_tau (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM0 : MultJStmt k e 0) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → (rho k e n).natAbs ≤ (tau n).natAbs := fun n hn0 =>
  mult_dom (fun n => (rho k e n).natAbs) (fun n => (tau n).natAbs)
    (fun a b ha hb hc => by
      show (rho k e (a * b)).natAbs = _
      rw [rho_mult k e hK hM0 a b ha hb hc]; exact natAbs_mul _ _)
    (fun a b ha hb hc => by
      show (tau (a * b)).natAbs = _
      rw [tau_mult a b ha hb hc]; exact natAbs_mul _ _)
    (by
      obtain ⟨h0, _⟩ := rho_dpow k e h1d hp hn hK
      rw [Nat.pow_zero] at h0
      have ht := tau_pow LibMultUnique.prime2 0
      rw [Nat.pow_zero] at ht
      show (rho k e 1).natAbs ≤ (tau 1).natAbs
      rw [h0, ht]; exact Nat.le_refl 1)
    (fun p j hpP => by
      obtain ⟨M, hM, hle⟩ := rho_local k e h1d hp hn hpm hK hE hDich hpP (j + 1)
      show (rho k e (p ^ (j + 1))).natAbs ≤ (tau (p ^ (j + 1))).natAbs
      rw [hM, tau_pow hpP]; exact hle) n n (Nat.le_refl n) hn0

open LibNormAll in
theorem rho_nn7 : ∀ n, 0 < n → rho 0 6 n = (((rho 0 6 n).natAbs : Nat) : Int) :=
  rho_nn 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 (amultJ7 0) dich7

open LibNormAll in
theorem rho_le_tau7 : ∀ n, 0 < n → (rho 0 6 n).natAbs ≤ (tau n).natAbs :=
  rho_le_tau 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 (amultJ7 0) dich7

theorem rho_nn163 : ∀ n, 0 < n → rho 39 162 n = (((rho 39 162 n).natAbs : Nat) : Int) :=
  rho_nn 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 (amultJ163 0)
    (dich_Kodd 19 LibRepClassOne.rep163)

theorem rho_le_tau163 : ∀ n, 0 < n → (rho 39 162 n).natAbs ≤ (tau n).natAbs :=
  rho_le_tau 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 (amultJ163 0)
    (dich_Kodd 19 LibRepClassOne.rep163)

end LibARhoBound

#print axioms LibARhoBound.rho_split
#print axioms LibARhoBound.rho_inert
#print axioms LibARhoBound.mu_partial
#print axioms LibARhoBound.rho_dpow
#print axioms LibARhoBound.rho_local
#print axioms LibARhoBound.rho_nn
#print axioms LibARhoBound.rho_le_tau
#print axioms LibARhoBound.rho_nn7
#print axioms LibARhoBound.rho_le_tau7
#print axioms LibARhoBound.rho_nn163
#print axioms LibARhoBound.rho_le_tau163
