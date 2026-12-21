/-
  lib/acc/AccFieldTowerD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2a): finite fields of
  every prime-power size as a function (the constructive form of LibAccClosedField.ff_any).
    stepD F r1     one prime step: Artin–Schreier when r1 = p1, Kummer otherwise (step_spec: p1 kept, e multiplied by r1 + 1)
    degD F0 B n    the tower over F0 whose exponent is a multiple of n, along the least prime factors of n (deg_spec)
    baseD k        F_2 or F_p (p = k + 1, the index m found by findD) (base_spec)
    ffD k f        the Frobenius-fixed subfield of degD: finite-field data of characteristic k + 1 and size exactly
                   (k + 1)^f (ff_spec)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldStepD

namespace LibAccFieldTowerD
open DetChain LibRing LibTPoly LibKumTower LibKumTowerList LibAccFieldStepD LibAccFactorD LibMod LibFixFD LibFixSub LibKumUnits LibDist

theorem um_of {R : Type} (F : FFData R) (r1 : Nat) (h : md (r1 + 1) (usz F) = 0) :
    (erase F.dec F.K.zero F.els).length = (r1 + 1) * dv (r1 + 1) (usz F) := by
  have s := spec (r1 + 1) (usz F)
  rw [h] at s; exact s

/-- one prime step. -/
def stepD {R : Type} (F : FFData R) (r1 : Nat) (hN : 1 ≤ r1) (hr : LibZp.Prime1 r1) : Σ T : Type, FFData T :=
  match Nat.decEq r1 F.p1 with
  | isTrue _ => ⟨TP R F.p1, asD F⟩
  | isFalse _ => match Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue h => ⟨TP R r1, kumD F r1 hN hr (dv (r1 + 1) (usz F)) (um_of F r1 h)⟩
    | isFalse _ => ⟨R, F⟩

theorem step_spec {R : Type} (F : FFData R) (r1 : Nat) (hN : 1 ≤ r1) (hr : LibZp.Prime1 r1)
    (hq : LibPrimePow.Prime (r1 + 1)) (t : Nat) (ht : F.e = r1 * t) :
    (stepD F r1 hN hr).2.p1 = F.p1 ∧ (stepD F r1 hN hr).2.e = F.e * (r1 + 1) := by
  unfold stepD
  cases Nat.decEq r1 F.p1 with
  | isTrue h => exact ⟨rfl, congrArg (fun z => F.e * (z + 1)) h.symm⟩
  | isFalse hne =>
    cases hz : Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue _ => exact ⟨rfl, rfl⟩
    | isFalse hm =>
      have hnd : ¬ (r1 + 1) ∣ (F.p1 + 1) := fun hd =>
        match F.hp (r1 + 1) hd with
        | Or.inl h1 => LibMixTower.not_one hN h1
        | Or.inr h2 => hne (Nat.succ.inj h2)
      obtain ⟨M, hM⟩ := LibKumStepNat.step_nat r1 hq (F.p1 + 1) hnd F.e t ht
      have hU : usz F = (r1 + 1) * M := Nat.succ.inj ((show usz F + 1 = _ from F.hQ).trans hM)
      exact absurd (md_zero_of_dvd (Nat.zero_lt_succ r1) ⟨M, hU⟩) hm

/-- the tower whose exponent is a multiple of n. -/
def degD {R : Type} (F0 : FFData R) : Nat → Nat → Σ T : Type, FFData T
  | 0, _ => ⟨R, F0⟩
  | B + 1, n => match Nat.decLe 2 n with
    | isFalse _ => ⟨R, F0⟩
    | isTrue h2 => stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
        (LibPrimeB.prime1_of_prime (prime_lpk n h2))

theorem deg_spec {R : Type} (F0 : FFData R) (h0 : F0.e = 1) : ∀ B n, n ≤ B → 1 ≤ n →
    (degD F0 B n).2.p1 = F0.p1 ∧ ∃ k, (degD F0 B n).2.e = n * k
  | 0, _, hB, h1 => absurd (Nat.le_trans h1 hB) (Nat.not_succ_le_zero 0)
  | B + 1, n, hB, h1 => by
    show (match Nat.decLe 2 n with
      | isFalse _ => (⟨R, F0⟩ : Σ T : Type, FFData T)
      | isTrue h2 => stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
          (LibPrimeB.prime1_of_prime (prime_lpk n h2))).2.p1 = F0.p1 ∧
      ∃ k, (match Nat.decLe 2 n with
      | isFalse _ => (⟨R, F0⟩ : Σ T : Type, FFData T)
      | isTrue h2 => stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
          (LibPrimeB.prime1_of_prime (prime_lpk n h2))).2.e = n * k
    cases Nat.decLe 2 n with
    | isFalse hn2 =>
      match n, h1, hn2 with
      | 0, h1, _ => exact absurd h1 (Nat.not_succ_le_zero 0)
      | 1, _, _ => exact ⟨rfl, 1, h0⟩
      | n + 2, _, hn2 => exact absurd (Nat.le_add_left 2 n) hn2
    | isTrue h2 =>
      show (stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
          (LibPrimeB.prime1_of_prime (prime_lpk n h2))).2.p1 = F0.p1 ∧
        ∃ k, (stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
          (LibPrimeB.prime1_of_prime (prime_lpk n h2))).2.e = n * k
      have hqd := (lpk_dvd n h2).2
      have hq := prime_lpk n h2
      have s := spec (lpk n + 2) n
      rw [md_zero_of_dvd (Nat.zero_lt_succ _) hqd] at s
      have hm1 : 1 ≤ dv (lpk n + 2) n := by
        generalize dv (lpk n + 2) n = m at s
        cases m with
        | zero => rw [s] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
        | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      have hlt : dv (lpk n + 2) n * (lpk n + 1) < n := by
        generalize dv (lpk n + 2) n = m at s hm1
        generalize lpk n = j at s
        rw [s]
        refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hm1) (Nat.le_of_eq ?_)
        show m * (j + 1) + m = (j + 2) * m + 0; lib_nat
      have hn'1 : 1 ≤ dv (lpk n + 2) n * (lpk n + 1) := Nat.le_trans hm1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _)))
      obtain ⟨hp1, k1, hk1⟩ := deg_spec F0 h0 B (dv (lpk n + 2) n * (lpk n + 1))
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hB)) hn'1
      obtain ⟨sp, se⟩ := step_spec (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
        (LibPrimeB.prime1_of_prime hq) hq (dv (lpk n + 2) n * k1) (by rw [hk1]; generalize dv (lpk n + 2) n = a; generalize lpk n + 1 = b; lib_nat)
      refine ⟨sp.trans hp1, (lpk n + 1) * k1, ?_⟩
      rw [se, hk1]
      have key : ∀ a b c, n = (b + 2) * a + 0 → a * (b + 1) * c * (b + 1 + 1) = n * ((b + 1) * c) := by
        intro a b c hs; rw [hs]; lib_nat
      exact key _ _ _ s

/-- the index m with k + 2 = 2m + 2. -/
def mOf (k : Nat) : Nat := findD (fun j => Nat.beq (k + 2) (LibEulerCrit.k j)) (k + 3)

/-- the prime field F_(k+1). -/
def baseD : (k : Nat) → LibZp.Prime1 k → Σ T : Type, FFData T
  | 0, _ => ⟨Bool, LibF2Data.f2Data⟩
  | 1, _ => ⟨Bool, LibF2Data.f2Data⟩
  | k + 2, hp => match Nat.decEq (k + 2) (LibEulerCrit.k (mOf k)) with
    | isTrue h => ⟨_, LibFpData.fpData (mOf k) (h ▸ hp)⟩
    | isFalse _ => ⟨Bool, LibF2Data.f2Data⟩

theorem base_spec : ∀ (k : Nat) (_hk : 1 ≤ k) (hp : LibZp.Prime1 k), (baseD k hp).2.p1 = k ∧ (baseD k hp).2.e = 1
  | 0, hk, _ => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _, _ => ⟨rfl, rfl⟩
  | k + 2, _, hp => by
    show (match Nat.decEq (k + 2) (LibEulerCrit.k (mOf k)) with
      | isTrue h => (⟨_, LibFpData.fpData (mOf k) (h ▸ hp)⟩ : Σ T : Type, FFData T)
      | isFalse _ => ⟨Bool, LibF2Data.f2Data⟩).2.p1 = k + 2 ∧
      (match Nat.decEq (k + 2) (LibEulerCrit.k (mOf k)) with
      | isTrue h => (⟨_, LibFpData.fpData (mOf k) (h ▸ hp)⟩ : Σ T : Type, FFData T)
      | isFalse _ => ⟨Bool, LibF2Data.f2Data⟩).2.e = 1
    cases hd : Nat.decEq (k + 2) (LibEulerCrit.k (mOf k)) with
    | isTrue h => exact ⟨h.symm, rfl⟩
    | isFalse hne =>
      obtain ⟨m0, hm0⟩ := LibAccClosedField.odd_k k hp
      have hP : Nat.beq (k + 2) (LibEulerCrit.k m0) = true := by rw [← hm0]; exact LibAccMixedSeeds.beq_self _
      have hlt : m0 < k + 3 := by
        have e : LibEulerCrit.k m0 = 2 * m0 + 2 := rfl
        have e3 : k + 3 = LibEulerCrit.k m0 + 1 := congrArg (· + 1) hm0
        rw [e3, e]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m0) (Nat.le_trans (Nat.le_add_left (m0 + 1) (m0 + 2))
          (Nat.le_of_eq (by lib_nat : m0 + 2 + (m0 + 1) = 2 * m0 + 2 + 1)))
      have hf := find_lt (fun j => Nat.beq (k + 2) (LibEulerCrit.k j)) (k + 3) m0 hlt hP
      exact absurd (LibAccMixedSeeds.eq_of_beq (k + 2) (LibEulerCrit.k (mOf k))
        ((find_all (fun j => Nat.beq (k + 2) (LibEulerCrit.k j)) (k + 3)).2.1 hf)) hne

theorem e_of {e f : Nat} (hz : md f e = 0) : e = f * dv f e := by
  have s := spec f e
  rw [hz] at s; exact s

/-- **Finite fields of size (k + 1)^f, as a function.** -/
def ffD (k : Nat) (hp : LibZp.Prime1 k) (f : Nat) : Σ T : Type, FFData T :=
  match Nat.decLe 1 f with
  | isFalse _ => degD (baseD k hp).2 f f
  | isTrue hn => match Nat.decEq (md f (degD (baseD k hp).2 f f).2.e) 0 with
    | isFalse _ => degD (baseD k hp).2 f f
    | isTrue hz => ⟨_, fixD (degD (baseD k hp).2 f f).2 f (degD (baseD k hp).2 f f).2.e
        (dv f (degD (baseD k hp).2 f f).2.e) hn (degD (baseD k hp).2 f f).2.hQ (e_of hz)⟩

theorem ff_spec (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (f : Nat) (hf : 1 ≤ f) :
    (ffD k hp f).2.p1 = k ∧ usz (ffD k hp f).2 + 1 = (k + 1) ^ f := by
  obtain ⟨b1, b2⟩ := base_spec k hk hp
  obtain ⟨d1, k1, d2⟩ := deg_spec (baseD k hp).2 b2 f f (Nat.le_refl f) hf
  have hz : md f (degD (baseD k hp).2 f f).2.e = 0 := by
    rw [d2]; exact md_zero_of_dvd (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hf) ⟨k1, rfl⟩
  unfold ffD
  cases Nat.decLe 1 f with
  | isFalse hn => exact absurd hf hn
  | isTrue hn =>
    cases hd : Nat.decEq (md f (degD (baseD k hp).2 f f).2.e) 0 with
    | isFalse hne => exact absurd hz hne
    | isTrue hz' =>
      refine ⟨d1.trans b1, ?_⟩
      have h := fix_size (degD (baseD k hp).2 f f).2 f _ _ hn (degD (baseD k hp).2 f f).2.hQ (e_of hz')
      exact h.trans (congrArg (fun z => (z + 1) ^ f) (d1.trans b1))

end LibAccFieldTowerD

#print axioms LibAccFieldTowerD.um_of
#print axioms LibAccFieldTowerD.step_spec
#print axioms LibAccFieldTowerD.deg_spec
#print axioms LibAccFieldTowerD.base_spec
#print axioms LibAccFieldTowerD.e_of
#print axioms LibAccFieldTowerD.ff_spec
