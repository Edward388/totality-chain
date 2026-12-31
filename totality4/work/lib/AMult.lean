/-
  lib/AMult.lean — T46 shared library (G2462–G2464, for agent1 T48 (the CM coefficients are multiplicative)):
  for the class-number-one orders (tables of lib/SignTable, dichotomy lib/FactorStrict.Dich):
    pN_pow        pN p e = p^e
    parity        p^e = Q^j or Q^j·p, Q = p²
    aS_one        a(1) = 1
    Cop           coprimality
    amult         Cop m n ⇒ a(mn) = a(m) a(n)
    MultStmt, mult_of, amult7 … amult163   the six instances
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APow
import lib.PrimePow
import lib.AZero
import lib.NormAll

namespace LibAMult
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec LibNormList
  LibNormSplit LibASum LibHeckeS LibFactorO LibFactorStrict LibEuclidO LibInertA LibPiDvd
  LibApq LibASq LibAPn LibARec LibAQPow LibAPow LibAZero

theorem pN_pow (p : Nat) : ∀ e, pN p e = p ^ e
  | 0 => rfl
  | e + 1 => by show p * pN p e = p ^ e * p; rw [pN_pow p e]; exact Nat.mul_comm _ _

theorem parity (p : Nat) : ∀ e, (∃ j, pN p e = pN (p * p) j) ∨ (∃ j, pN p e = pN (p * p) j * p)
  | 0 => Or.inl ⟨0, rfl⟩
  | e + 1 => by
    cases parity p e with
    | inl h =>
      obtain ⟨j, hj⟩ := h
      exact Or.inr ⟨j, by show p * pN p e = _; rw [hj]; exact Nat.mul_comm _ _⟩
    | inr h =>
      obtain ⟨j, hj⟩ := h
      exact Or.inl ⟨j + 1, by show p * pN p e = p * p * pN (p * p) j; rw [hj]; lib_nat⟩

/-- the only normalized element of norm 1 is 1. -/
theorem nrmL_one_mem (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) :
    ∀ g, g ∈ nrmL k e 1 ↔ g = (1, 0) := fun g => by
    refine (nrmL_iff k e 1 g).trans ⟨fun ⟨hg1, hg2⟩ => ?_, fun h => ?_⟩
    · cases unit_of_norm1 k g hg1 with
      | inl e1 => exact e1
      | inr e1 =>
        exfalso
        rw [e1] at hg2
        obtain ⟨s, c, hc⟩ := hg2.2
        apply neg_one_of_table e hn
        refine ⟨s, c, ?_⟩
        have : rho ((k + 2 : Nat) : Int) ((-1, 0) : Int × Int) = -1 := by
          show -1 + 2 * ((k + 2 : Nat) : Int) * 0 = -1; lib_int
        rw [this] at hc
        rw [← hc]; lib_int
    · rw [h]; exact ⟨norm_one _, nrm_one h1 _⟩

/-- **a(1) = 1.** -/
theorem aS_one (k e : Nat) (h1 : 1 < e + 1) (hn : negT (e + 1) = true) : aS k e 1 = (1, 0) := by
  have hm := nrmL_one_mem k e h1 hn
  show sumL (nrmL k e 1) = _
  rw [single_list _ _ (nd_nrmL k e 1) hm]
  show ((1 + 0, 0 + 0) : Int × Int) = (1, 0)
  exact pair_eq (by lib_int) (by lib_int)

def Cop (m n : Nat) : Prop := ∀ d, d ∣ m → d ∣ n → d = 1

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨u * v, by rw [hv, hu]; lib_nat⟩

theorem euclid_nat {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) {a b : Nat} (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b := fun ⟨c, hc⟩ => by
  have h : IDv (p : Int) ((a : Int) * (b : Int)) := ⟨(c : Int), by
    show ((a * b : Nat) : Int) = ((p * c : Nat) : Int); rw [hc]⟩
  cases euclid_int hP h with
  | inl h' => exact ha (idv_natAbs h')
  | inr h' => exact hb (idv_natAbs h')

theorem zero_mul'' (K : Int) (a : Int × Int) : mul K (0, 0) a = (0, 0) := by
  rw [mul_comm]; exact mul_zero' K a

/-- **Multiplicativity of the CM coefficients.** -/
theorem amult (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ B m n, m ≤ B → 0 < m → Cop m n → aS k e (m * n) = mul ((k + 2 : Nat) : Int) (aS k e m) (aS k e n)
  | 0, m, _, hm, hm0, _ => absurd (Nat.lt_of_lt_of_le hm0 hm) (Nat.lt_irrefl 0)
  | B + 1, m, n, hm, hm0, hc => by
    have hD := prime_of_table h1 hp
    cases Nat.lt_or_ge m 2 with
    | inl hlt =>
      have e1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hm0
      rw [e1, Nat.one_mul, aS_one k e h1 hn, one_mul']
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
      have hc0 : Cop m0 n := fun d h1' h2' => hc d (dvd_trans' h1' hm0m) h2'
      have hpn : ¬ p ∣ n := fun h => by
        have := hc p hpdm h
        rw [this] at hp1; exact Nat.lt_irrefl 1 hp1
      have hpm0n : ¬ p ∣ m0 * n := euclid_nat hP hm0p hpn
      have IH := amult k e h1 hp hn hpm hK hDich B m0 n hm0N hm0pos hc0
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
        rw [a_ram k e hD hK _ hdmn, a_ram k e hD hK _ hdm, zero_mul'']
      | isFalse hpd =>
        cases hDich p hpP with
        | inl hsplit =>
          obtain ⟨π, hπ⟩ := hsplit
          obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1 hp hn hpm _ hK hP hpd π hπ
          obtain ⟨x, y⟩ := π'
          have hxy : N ((k + 2 : Nat) : Int) x y = (p : Int) := hπ'N
          rw [hmn, a_pmn k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ'n (m0 * n) hpm0n E, IH, hmE,
            a_pmn k e h1 hp hn hpm hK hP hp1 hpd x y hxy hπ'n m0 hm0p E, mul_assoc]
        | inr hI =>
          have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => by
            cases hP (e + 1) (idv_natAbs h) with
            | inl e1 => rw [e1] at h1; exact Nat.lt_irrefl 1 h1
            | inr e2 => exact hpd e2.symm
          cases parity p E with
          | inl hev =>
            obtain ⟨j, hj⟩ := hev
            rw [hmn, hj, a_qpow_even k e h1 hp hn hpm hK p hp1 hI hqd j (m0 * n), IH, hmE, hj,
              a_qpow_even k e h1 hp hn hpm hK p hp1 hI hqd j m0, mul_assoc]
          | inr hod =>
            obtain ⟨j, hj⟩ := hod
            have e1 : m * n = pN (p * p) j * (p * (m0 * n)) := by rw [hmn, hj]; lib_nat
            have e2 : m = pN (p * p) j * (p * m0) := by rw [hmE, hj]; lib_nat
            rw [e1, a_qpow_odd k e h1 hp hn hpm hK p hp1 hI hqd j (m0 * n) hpm0n, e2,
              a_qpow_odd k e h1 hp hn hpm hK p hp1 hI hqd j m0 hm0p, zero_mul'']

/-- the statement for one discriminant. -/
def MultStmt (k e : Nat) : Prop :=
  ∀ m n, 0 < m → Cop m n → aS k e (m * n) = mul ((k + 2 : Nat) : Int) (aS k e m) (aS k e n)

theorem mult_of (k e : Nat) (h1 : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (hDich : Dich ((k + 2 : Nat) : Int)) : MultStmt k e := fun m n hm hc =>
  amult k e h1 hp hn hpm hK hDich m m n (Nat.le_refl m) hm hc

open LibNormAll in
theorem amult7 : MultStmt 0 6 :=
  mult_of 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl dich7
open LibNormAll in
theorem amult11 : MultStmt 1 10 :=
  mult_of 1 10 (by decide) (split3 t11).1 (split3 t11).2.1 (split3 t11).2.2 rfl (dich_Kodd 0 LibRepClassOne.rep11)
open LibNormAll in
theorem amult19 : MultStmt 3 18 :=
  mult_of 3 18 (by decide) (split3 t19).1 (split3 t19).2.1 (split3 t19).2.2 rfl (dich_Kodd 1 LibRepClassOne.rep19)
open LibNormAll in
theorem amult43 : MultStmt 9 42 :=
  mult_of 9 42 (by decide) (split3 t43).1 (split3 t43).2.1 (split3 t43).2.2 rfl (dich_Kodd 4 LibRepClassOne.rep43)
open LibNormAll in
theorem amult67 : MultStmt 15 66 :=
  mult_of 15 66 (by decide) (split3 t67).1 (split3 t67).2.1 (split3 t67).2.2 rfl (dich_Kodd 7 LibRepClassOne.rep67)
theorem amult163 : MultStmt 39 162 :=
  mult_of 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl (dich_Kodd 19 LibRepClassOne.rep163)

end LibAMult

#print axioms LibAMult.pN_pow
#print axioms LibAMult.parity
#print axioms LibAMult.nrmL_one_mem
#print axioms LibAMult.aS_one
#print axioms LibAMult.euclid_nat
#print axioms LibAMult.amult
#print axioms LibAMult.amult7
#print axioms LibAMult.amult11
#print axioms LibAMult.amult19
#print axioms LibAMult.amult43
#print axioms LibAMult.amult67
#print axioms LibAMult.amult163

#print axioms LibAMult.dvd_trans'
#print axioms LibAMult.zero_mul''
#print axioms LibAMult.mult_of
