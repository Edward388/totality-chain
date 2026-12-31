/-
  lib/AJMult2.lean — T46 shared library (G2521, for agent1 (CM forms of weight j + 1 are multiplicative)):
  the ψ^j coefficients aJ(n) = Σ_{N β = n, β normalized} β^j (lib/AHeckeJ):
    aJ_one'        aJ(1) = 1
    aJ_ram         d ∣ n ⇒ aJ(n) = 0
    aJ_inert_once  q inert, q ∣ n once ⇒ aJ(n) = 0
    aJ_qqn, aJ_qq  q inert: aJ(q² n) = aS(q²)^j aJ(n),  aJ(q²) = aS(q²)^j
    aJ_qpow_even/odd
    amultJ, MultJStmt, multJ_of, amultJ7 … amultJ163    Cop m n ⇒ aJ(mn) = aJ(m) aJ(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AJMult
import lib.AQn
import lib.AZero
import lib.AMult
import lib.NormAll

namespace LibAJMult2
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibInertA LibFactorStrict LibFactorO LibApq LibAPn LibARec LibAPow LibAHeckeJ
  LibAQPow LibAJMult LibAQn LibAZero LibAMult

theorem pw_one_base (K : Int) : ∀ j, pw K (1, 0) j = (1, 0)
  | 0 => rfl
  | j + 1 => by show mul K (1, 0) (pw K (1, 0) j) = (1, 0); rw [pw_one_base K j, one_mul']

theorem aJ_one' (k e j : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) : aJ k e j 1 = (1, 0) := by
  show sumPow _ j (nrmL k e 1) = _
  rw [single_list _ _ (nd_nrmL k e 1) (nrmL_one_mem k e h1 hn)]
  show add (pw _ (1, 0) j) (0, 0) = _
  rw [pw_one_base, add_zero']

theorem aJ_empty (k e j n : Nat) (h : ∀ g, g ∈ nrmL k e n → False) : aJ k e j n = (0, 0) := by
  show sumPow _ j (nrmL k e n) = _
  rw [nil_of_empty _ h]; rfl

theorem aJ_ram (k e j : Nat) (hD : ∀ x, x ∣ e + 1 → x = 1 ∨ x = e + 1)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (n : Nat) (hn : IDv ((e + 1 : Nat) : Int) (n : Int)) :
    aJ k e j n = (0, 0) := aJ_empty k e j n (ram_empty k e hD hK n hn)

theorem aJ_inert_once (k e j : Nat) (q m : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q)
    (hm : ¬ q ∣ m) : aJ k e j (q * m) = (0, 0) := aJ_empty k e j (q * m) (inert_once_empty k e q m h1 hI hm)

theorem aJ_qqn (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) (n : Nat) :
    aJ k e j (q * q * n) = mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (aS k e (q * q)) j) (aJ k e j n) := by
  obtain ⟨_, hinj, mem⟩ := qqn_mem k e h1d hp hn hpm hK q h1 hI hqd n
  have hf : ∀ a b, (fun g => pw ((k + 2 : Nat) : Int) g j) (mul ((k + 2 : Nat) : Int) a b) =
      mul ((k + 2 : Nat) : Int) ((fun g => pw ((k + 2 : Nat) : Int) g j) a) ((fun g => pw ((k + 2 : Nat) : Int) g j) b) :=
    fun a b => pw_mul_distrib _ a b j
  show sumPow _ j (nrmL k e (q * q * n)) = _
  rw [sumPow_eq, sumF_eq _ _ (nd_nrmL k e _) _ (nd_mapM _ _ hinj _ (nd_nrmL k e n)) mem, sumF_mapM _ _ hf]
  show _ = mul _ _ (sumPow _ j (nrmL k e n))
  rw [sumPow_eq]

theorem aJ_qq (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) :
    aJ k e j (q * q) = pw ((k + 2 : Nat) : Int) (aS k e (q * q)) j := by
  have h := aJ_qqn k e j h1d hp hn hpm hK q h1 hI hqd 1
  rw [Nat.mul_one, aJ_one' k e j h1d hn, mul_comm, one_mul'] at h
  exact h

theorem aJ_qpow_even (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) :
    ∀ i n, aJ k e j (pN (q * q) i * n) = mul ((k + 2 : Nat) : Int) (pw ((k + 2 : Nat) : Int) (aJ k e j (q * q)) i) (aJ k e j n)
  | 0, n => by
    rw [show pN (q * q) 0 * n = n from Nat.one_mul n]
    exact (one_mul' _ _).symm
  | i + 1, n => by
    rw [show pN (q * q) (i + 1) * n = q * q * (pN (q * q) i * n) by show q * q * pN (q * q) i * n = _; lib_nat,
      aJ_qqn k e j h1d hp hn hpm hK q h1 hI hqd, aJ_qpow_even k e j h1d hp hn hpm hK q h1 hI hqd i n, mul_assoc,
      ← aJ_qq k e j h1d hp hn hpm hK q h1 hI hqd]
    rfl

theorem aJ_qpow_odd (k e j : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (i n : Nat) (hqn : ¬ q ∣ n) : aJ k e j (pN (q * q) i * (q * n)) = (0, 0) := by
  rw [aJ_qpow_even k e j h1d hp hn hpm hK q h1 hI hqd i (q * n), aJ_inert_once k e j q n h1 hI hqn, mul_zero']

/-- **Multiplicativity of the ψ^j coefficients.** -/
theorem amultJ (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ B m n, m ≤ B → 0 < m → Cop m n → aJ k e j (m * n) = mul ((k + 2 : Nat) : Int) (aJ k e j m) (aJ k e j n)
  | 0, m, _, hm, hm0, _ => absurd (Nat.lt_of_lt_of_le hm0 hm) (Nat.lt_irrefl 0)
  | B + 1, m, n, hm, hm0, hc => by
    have hD := prime_of_table h1 hp
    cases Nat.lt_or_ge m 2 with
    | inl hlt =>
      have e1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hm0
      rw [e1, Nat.one_mul, aJ_one' k e j h1 hn, one_mul']
    | inr hge =>
      obtain ⟨p, hpP, hpdm⟩ := LibPrimePow.exists_prime_dvd m m (Nat.le_refl m) hge
      obtain ⟨E, m0, hmE, hm0p⟩ := LibPrimePow.split_q hpP m m (Nat.le_refl m) hm0
      have hp1 : 1 < p := hpP.1
      have hP : ∀ d, d ∣ p → d = 1 ∨ d = p := hpP.2
      rw [← pN_pow] at hmE
      -- basic facts on m0
      have hm0pos : 0 < m0 := by
        cases m0 with
        | zero => rw [hmE] at hm0; exact absurd hm0 (Nat.lt_irrefl 0)
        | succ m0 => exact Nat.succ_pos m0
      have hE : 0 < E := by
        cases E with
        | zero =>
          exfalso; apply hm0p
          have : m = m0 := by rw [hmE]; exact Nat.one_mul m0
          rw [← this]; exact hpdm
        | succ E => exact Nat.succ_pos E
      have hlt0 : m0 < m := by
        obtain ⟨E', hE'⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by
          cases E with
          | zero => exact absurd hE (Nat.lt_irrefl 0)
          | succ E => rfl⟩
        rw [hmE, hE']
        show m0 < p * pN p E' * m0
        have hpos : 0 < pN p E' := by rw [pN_pow]; exact LibPrimePow.pow_pos (Nat.lt_trans (Nat.succ_pos 0) hp1) E'
        obtain ⟨t, ht⟩ := Nat.le.dest hpos
        obtain ⟨s, hs⟩ := Nat.le.dest hp1
        rw [← ht, ← hs]
        show m0 < (1 + 1 + s) * (1 + t) * m0
        obtain ⟨u, hu⟩ := Nat.le.dest hm0pos
        rw [← hu]
        show 1 + u < (1 + 1 + s) * (1 + t) * (1 + u)
        have : (1 + 1 + s) * (1 + t) * (1 + u) = (1 + u) + ((1 + u) + (s + t + s * t + t) * (1 + u)) := by lib_nat
        rw [this]
        have hY : 1 ≤ (1 + u) + (s + t + s * t + t) * (1 + u) :=
          Nat.le_trans (Nat.le_add_right 1 u) (Nat.le_add_right (1 + u) _)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hY _)
      have hm0N : m0 ≤ B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt0 hm)
      have hm0m : m0 ∣ m := ⟨pN p E, by rw [hmE]; exact Nat.mul_comm _ _⟩
      have hc0 : Cop m0 n := fun d h1' h2' => hc d (LibAMult.dvd_trans' h1' hm0m) h2'
      have hpn : ¬ p ∣ n := fun h => by
        have := hc p hpdm h
        rw [this] at hp1; exact Nat.lt_irrefl 1 hp1
      have hpm0n : ¬ p ∣ m0 * n := euclid_nat hP hm0p hpn
      have IH := amultJ k e j h1 hp hn hpm hK hDich B m0 n hm0N hm0pos hc0
      have hmn : m * n = pN p E * (m0 * n) := by rw [hmE]; lib_nat
      cases Nat.decEq p (e + 1) with
      | isTrue hpd =>
        -- ramified
        have hdm : IDv ((e + 1 : Nat) : Int) (m : Int) := by
          obtain ⟨c, hc'⟩ := hpdm
          exact ⟨(c : Int), by rw [← hpd]; show ((m : Nat) : Int) = ((p * c : Nat) : Int); rw [hc']⟩
        have hdmn : IDv ((e + 1 : Nat) : Int) ((m * n : Nat) : Int) := by
          obtain ⟨c, hc'⟩ := hdm
          exact ⟨c * (n : Int), by show (m : Int) * (n : Int) = _; rw [hc']; lib_int⟩
        rw [aJ_ram k e j hD hK _ hdmn, aJ_ram k e j hD hK _ hdm, zero_mul'']
      | isFalse hpd =>
        cases hDich p hpP with
        | inl hsplit =>
          obtain ⟨π, hπ⟩ := hsplit
          obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1 hp hn hpm _ hK hP hpd π hπ
          obtain ⟨x, y⟩ := π'
          have hxy : N ((k + 2 : Nat) : Int) x y = (p : Int) := hπ'N
          rw [hmn, aJ_pmn k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ'n (m0 * n) hpm0n E, IH, hmE,
            aJ_pmn k e j h1 hp hn hpm hK hP hp1 hpd x y hxy hπ'n m0 hm0p E, mul_assoc]
        | inr hI =>
          have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => by
            cases hP (e + 1) (idv_natAbs h) with
            | inl e1 => rw [e1] at h1; exact Nat.lt_irrefl 1 h1
            | inr e2 => exact hpd e2.symm
          cases parity p E with
          | inl hev =>
            obtain ⟨i, hj⟩ := hev
            rw [hmn, hj, aJ_qpow_even k e j h1 hp hn hpm hK p hp1 hI hqd i (m0 * n), IH, hmE, hj,
              aJ_qpow_even k e j h1 hp hn hpm hK p hp1 hI hqd i m0, mul_assoc]
          | inr hod =>
            obtain ⟨i, hj⟩ := hod
            have e1 : m * n = pN (p * p) i * (p * (m0 * n)) := by rw [hmn, hj]; lib_nat
            have e2 : m = pN (p * p) i * (p * m0) := by rw [hmE, hj]; lib_nat
            rw [e1, aJ_qpow_odd k e j h1 hp hn hpm hK p hp1 hI hqd i (m0 * n) hpm0n, e2,
              aJ_qpow_odd k e j h1 hp hn hpm hK p hp1 hI hqd i m0 hm0p, zero_mul'']

/-- the statement for one discriminant and one power j. -/
def MultJStmt (k e j : Nat) : Prop :=
  ∀ m n, 0 < m → Cop m n → aJ k e j (m * n) = mul ((k + 2 : Nat) : Int) (aJ k e j m) (aJ k e j n)

theorem multJ_of (k e j : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) : MultJStmt k e j := fun m n hm hc =>
  amultJ k e j h1 hp hn hpm hK hDich m m n (Nat.le_refl m) hm hc

open LibNormAll in
theorem amultJ7 (j : Nat) : MultJStmt 0 6 j :=
  multJ_of 0 6 j (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl dich7
open LibNormAll in
theorem amultJ11 (j : Nat) : MultJStmt 1 10 j :=
  multJ_of 1 10 j (by decide) (split3 t11).1 (split3 t11).2.1 (split3 t11).2.2 rfl (dich_Kodd 0 LibRepClassOne.rep11)
open LibNormAll in
theorem amultJ19 (j : Nat) : MultJStmt 3 18 j :=
  multJ_of 3 18 j (by decide) (split3 t19).1 (split3 t19).2.1 (split3 t19).2.2 rfl (dich_Kodd 1 LibRepClassOne.rep19)
open LibNormAll in
theorem amultJ43 (j : Nat) : MultJStmt 9 42 j :=
  multJ_of 9 42 j (by decide) (split3 t43).1 (split3 t43).2.1 (split3 t43).2.2 rfl (dich_Kodd 4 LibRepClassOne.rep43)
open LibNormAll in
theorem amultJ67 (j : Nat) : MultJStmt 15 66 j :=
  multJ_of 15 66 j (by decide) (split3 t67).1 (split3 t67).2.1 (split3 t67).2.2 rfl (dich_Kodd 7 LibRepClassOne.rep67)
theorem amultJ163 (j : Nat) : MultJStmt 39 162 j :=
  multJ_of 39 162 j (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl (dich_Kodd 19 LibRepClassOne.rep163)

end LibAJMult2

#print axioms LibAJMult2.aJ_one'
#print axioms LibAJMult2.aJ_ram
#print axioms LibAJMult2.aJ_qqn
#print axioms LibAJMult2.aJ_qq
#print axioms LibAJMult2.aJ_qpow_even
#print axioms LibAJMult2.aJ_qpow_odd
#print axioms LibAJMult2.amultJ
#print axioms LibAJMult2.amultJ7
#print axioms LibAJMult2.amultJ163

#print axioms LibAJMult2.pw_one_base
#print axioms LibAJMult2.aJ_empty
#print axioms LibAJMult2.aJ_inert_once
#print axioms LibAJMult2.multJ_of
#print axioms LibAJMult2.amultJ11
#print axioms LibAJMult2.amultJ19
#print axioms LibAJMult2.amultJ43
#print axioms LibAJMult2.amultJ67
