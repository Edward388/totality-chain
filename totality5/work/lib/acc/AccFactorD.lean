/-
  lib/acc/AccFactorD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2a): the certificates of
  AccFactor as a function (Prop-level ∃ cannot be read as data, so the construction is spelled out).
    findD P N      the first n < N with P n = true (N when there is none), by recursion on N
    find_all, find_lt   it is at most N, satisfies P when below N, is the least such, and is below N whenever
                   some j < N satisfies P (bounded search turns a decidable ∃ into a value)
    lpk m          the least divisor of m that is at least 2, minus 2 (prime_lpk: it is prime)
    vexp q m       the exponent of q in m (q^e ∣ m, q^(e+1) ∤ m)
    facD fuel m    trial division: (lpk m + 1, e) :: facD fuel (m / q^e)
    facD_ok        1 ≤ m ≤ fuel  ⇒  FacOK m (facD fuel m); facF m := facD m m is a certificate function for
                   every M (facF_ok), replacing the ∃ of AccFactor.fac_fun
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatParam

namespace LibAccFactorD
open LibMod LibAccModM LibAccLucasB LibAccCertPos LibCRTList LibZp LibAccFactor LibPrimePow

section
variable (P : Nat → Bool)

/-- the first n < N with P n (N if none). -/
def findD : Nat → Nat
  | 0 => 0
  | N + 1 => match Nat.blt (findD N) N with
    | true => findD N
    | false => match P N with
      | true => N
      | false => N + 1

theorem find_all : ∀ N, findD P N ≤ N ∧ (findD P N < N → P (findD P N) = true) ∧ (∀ j, j < findD P N → P j = false)
  | 0 => ⟨Nat.le_refl 0, fun h => absurd h (Nat.lt_irrefl 0), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨h1, h2, h3⟩ := find_all N
    show (match Nat.blt (findD P N) N with | true => findD P N | false => match P N with | true => N | false => N + 1) ≤ N + 1 ∧
      ((match Nat.blt (findD P N) N with | true => findD P N | false => match P N with | true => N | false => N + 1) < N + 1 →
        P (match Nat.blt (findD P N) N with | true => findD P N | false => match P N with | true => N | false => N + 1) = true) ∧
      (∀ j, j < (match Nat.blt (findD P N) N with | true => findD P N | false => match P N with | true => N | false => N + 1) → P j = false)
    cases hb : Nat.blt (findD P N) N with
    | true =>
      have hlt : findD P N < N := Nat.le_of_ble_eq_true hb
      exact ⟨Nat.le_trans h1 (Nat.le_succ N), fun _ => h2 hlt, h3⟩
    | false =>
      have hge : N ≤ findD P N := LibAccModelTr.ge_of_blt hb
      cases hp : P N with
      | true => exact ⟨Nat.le_succ N, fun _ => hp, fun j hj => h3 j (Nat.lt_of_lt_of_le hj hge)⟩
      | false =>
        refine ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), fun j hj => ?_⟩
        match Nat.lt_or_ge j N with
        | Or.inl h => exact h3 j (Nat.lt_of_lt_of_le h hge)
        | Or.inr h =>
          have e : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) h
          rw [e]; exact hp

theorem find_lt (N j : Nat) (hj : j < N) (hP : P j = true) : findD P N < N :=
  match Nat.lt_or_ge (findD P N) N with
  | Or.inl h => h
  | Or.inr h => absurd ((find_all P N).2.2 j (Nat.lt_of_lt_of_le hj h)) (fun e => Bool.noConfusion (hP.symm.trans e))

end

theorem beq_zero {a : Nat} (h : Nat.beq a 0 = true) : a = 0 := LibAccMixedSeeds.eq_of_beq a 0 h
theorem beq_zero' {a : Nat} (h : a = 0) : Nat.beq a 0 = true := by rw [h]; rfl

/-- the least divisor ≥ 2 of m, minus 2. -/
def lpk (m : Nat) : Nat := findD (fun k => Nat.beq (md (k + 2) m) 0) m

theorem lpk_dvd (m : Nat) (hm : 2 ≤ m) : lpk m < m ∧ lpk m + 2 ∣ m := by
  obtain ⟨j, hj⟩ := Nat.le.dest hm
  have hj2 : j + 2 = m := (Nat.add_comm j 2).trans hj
  have hP : Nat.beq (md (j + 2) m) 0 = true := by
    rw [← hj2]; exact beq_zero' (LibAccPnpBridge.md_m_self (Nat.zero_lt_succ _))
  have hjm : j < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq hj2))
  have hlt := find_lt (fun k => Nat.beq (md (k + 2) m) 0) m j hjm hP
  exact ⟨hlt, dvd_of_md_zero (beq_zero ((find_all (fun k => Nat.beq (md (k + 2) m) 0) m).2.1 hlt))⟩

theorem prime_lpk (m : Nat) (hm : 2 ≤ m) : Prime (lpk m + 2) := by
  obtain ⟨_, hd⟩ := lpk_dvd m hm
  refine ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)), fun d h => ?_⟩
  cases d with
  | zero => obtain ⟨c, hc⟩ := h; exact Nat.noConfusion (hc.trans (Nat.zero_mul c))
  | succ d => cases d with
  | zero => exact Or.inl rfl
  | succ j =>
    have hle : j + 2 ≤ lpk m + 2 := le_of_dvd (Nat.zero_lt_succ _) h
    match Nat.lt_or_ge j (lpk m) with
    | Or.inr h2 => exact Or.inr (congrArg (fun t => t + 2) (Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle)) h2))
    | Or.inl h2 =>
      have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
      have e := (find_all (fun k => Nat.beq (md (k + 2) m) 0) m).2.2 j h2
      have e2 : Nat.beq (md (j + 2) m) 0 = true :=
        beq_zero' (md_zero_of_dvd (Nat.zero_lt_succ _) (dvd_trans' h hd))
      exact absurd (e2.symm.trans e) (fun h => Bool.noConfusion h)

/-- the exponent of q in m. -/
def vexp (q m : Nat) : Nat := findD (fun e => !(Nat.beq (md (q ^ (e + 1)) m) 0)) (m + 1)

theorem pow_pos' {q : Nat} (hq : 1 ≤ q) (e : Nat) : 0 < q ^ e := LibAccClosedArith.one_le_pow hq e

theorem vexp_spec (q m : Nat) (hq : 2 ≤ q) (hm : 1 ≤ m) :
    vexp q m < m + 1 ∧ q ^ vexp q m ∣ m ∧ ¬ q ^ (vexp q m + 1) ∣ m := by
  have hq1 : 1 ≤ q := Nat.le_trans (Nat.le_succ 1) hq
  have hP : (!(Nat.beq (md (q ^ (m + 1)) m) 0)) = true := by
    have hlt : m < q ^ (m + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_pow_self hq (m + 1) |> Nat.le_trans (Nat.le_succ _))
    rw [md_of_lt (pow_pos' hq1 _) hlt]
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m => rfl
  have hlt := find_lt (fun e => !(Nat.beq (md (q ^ (e + 1)) m) 0)) (m + 1) m (Nat.lt_succ_self m) hP
  have hs := (find_all (fun e => !(Nat.beq (md (q ^ (e + 1)) m) 0)) (m + 1)).2.1 hlt
  have hmin := (find_all (fun e => !(Nat.beq (md (q ^ (e + 1)) m) 0)) (m + 1)).2.2
  refine ⟨hlt, ?_, fun hd => ?_⟩
  · show q ^ findD _ (m + 1) ∣ m
    generalize hE : findD (fun e => !(Nat.beq (md (q ^ (e + 1)) m) 0)) (m + 1) = E at hmin
    match E, hmin with
    | 0, _ => exact ⟨m, (Nat.one_mul m).symm⟩
    | j + 1, hmin =>
      have h := hmin j (Nat.lt_succ_self j)
      cases hb : Nat.beq (md (q ^ (j + 1)) m) 0 with
      | true => exact dvd_of_md_zero (beq_zero hb)
      | false => rw [hb] at h; exact Bool.noConfusion h
  · have e0 : md (q ^ (vexp q m + 1)) m = 0 := md_zero_of_dvd (pow_pos' hq1 _) hd
    have hs' : (!(Nat.beq (md (q ^ (vexp q m + 1)) m) 0)) = true := hs
    rw [e0] at hs'; exact Bool.noConfusion hs'

/-- trial division. -/
def facD : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, m => match Nat.blt m 2 with
    | true => []
    | false => (lpk m + 1, vexp (lpk m + 2) m) :: facD fuel (dv ((lpk m + 2) ^ vexp (lpk m + 2) m) m)

theorem facD_ok : ∀ fuel m, 1 ≤ m → m ≤ fuel → FacOK m (facD fuel m)
  | 0, _, h1, hN => absurd (Nat.le_trans h1 hN) (Nat.not_succ_le_zero 0)
  | fuel + 1, m, h1, hN => by
    show FacOK m (match Nat.blt m 2 with
      | true => [] | false => (lpk m + 1, vexp (lpk m + 2) m) :: facD fuel (dv ((lpk m + 2) ^ vexp (lpk m + 2) m) m))
    cases hb : Nat.blt m 2 with
    | true =>
      have e : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.le_of_ble_eq_true hb)) h1
      exact ⟨trivial, trivial, trivial, e.symm, Nat.zero_le m, trivial⟩
    | false =>
      have h2 : 2 ≤ m := LibAccModelTr.ge_of_blt hb
      have hq := prime_lpk m h2
      have hqd := (lpk_dvd m h2).2
      generalize hk : lpk m = k at hq hqd
      have hq2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
      obtain ⟨_, hE1, hE2⟩ := vexp_spec (k + 2) m hq2 h1
      generalize hE : vexp (k + 2) m = E at hE1 hE2
      have hQ0 : 0 < (k + 2) ^ E := pow_pos' (Nat.le_trans (Nat.le_succ 1) hq2) E
      have hsp := spec ((k + 2) ^ E) m
      rw [md_zero_of_dvd hQ0 hE1] at hsp
      generalize hn : dv ((k + 2) ^ E) m = n0 at hsp
      have he : m = (k + 2) ^ E * n0 := hsp.trans (Nat.add_zero _)
      match E, n0, he, hE2 with
      | 0, _, _, hE2 =>
        obtain ⟨c, hc⟩ := hqd
        exact absurd (⟨c, hc.trans (congrArg (· * c) (Nat.one_mul (k + 2)).symm)⟩ : (k + 2) ^ (0 + 1) ∣ m) hE2
      | _, 0, he, _ => exact absurd (Nat.le_trans h1 (Nat.le_of_eq (he.trans (Nat.mul_zero _)))) (Nat.not_succ_le_zero 0)
      | e + 1, n1 + 1, he, hE2 =>
        have hn0 : ¬ (k + 2) ∣ n1 + 1 := fun ⟨c, hc⟩ => hE2 ⟨c, by
          rw [he, hc]; show (k + 2) ^ e * (k + 2) * ((k + 2) * c) = (k + 2) ^ e * (k + 2) * (k + 2) * c
          generalize (k + 2) ^ e = a; lib_nat⟩
        have hQ : 2 ≤ (k + 2) ^ (e + 1) := Nat.le_trans hq2
          (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (pow_pos' (Nat.le_trans (Nat.le_succ 1) hq2) e)))
        have hQm : (k + 2) ^ (e + 1) ≤ m := by
          rw [he]; exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 n1))
        have hlt : n1 + 1 < m := by
          rw [he]
          refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (n1 + 1) hQ)
          show n1 + 1 < 2 * (n1 + 1)
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_of_eq (by lib_nat : n1 + 1 + 1 = 1 + (n1 + 1)))
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 1 n1) (n1 + 1)) (Nat.le_of_eq (by lib_nat : n1 + 1 + (n1 + 1) = 2 * (n1 + 1)))))
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ :=
          facD_ok fuel (n1 + 1) (Nat.le_add_left 1 n1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN))
        refine ⟨⟨hq.2, a1⟩, ⟨Nat.le_add_left 1 k, Nat.le_add_left 1 e, a2⟩, ⟨?_, a3⟩, ?_, ?_, ?_⟩
        · exact allL_cop _ (n1 + 1) (fun d h1 h2 => cop_pow hq hn0 (e + 1) d (by rw [← pp_eq_pow]; exact h1) h2)
            _ ⟨1, ((Nat.mul_one _).trans a4).symm⟩
        · show pp (k + 1 + 1) (e + 1) * prodL (qsOf _) = m
          rw [a4, pp_eq_pow]; exact he.symm
        · exact Nat.le_trans (Nat.succ_le_succ a5) hlt
        · exact ⟨Nat.le_trans (le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 1) h1) hqd) (Nat.le_refl _),
            Nat.le_trans (Nat.le_trans (Nat.le_succ _) (le_pow_self hq2 (e + 1))) hQm,
            pairLe_mono (Nat.le_of_lt hlt) _ a6⟩

/-- the certificate function. -/
def facF (m : Nat) : List (Nat × Nat) := facD m m

theorem facF_ok (M : Nat) : ∀ m, 1 ≤ m → m ≤ M → FacOK m (facF m) :=
  fun m h1 _ => facD_ok m m h1 (Nat.le_refl m)

end LibAccFactorD

#print axioms LibAccFactorD.find_all
#print axioms LibAccFactorD.find_lt
#print axioms LibAccFactorD.beq_zero
#print axioms LibAccFactorD.beq_zero'
#print axioms LibAccFactorD.lpk_dvd
#print axioms LibAccFactorD.prime_lpk
#print axioms LibAccFactorD.pow_pos'
#print axioms LibAccFactorD.vexp_spec
#print axioms LibAccFactorD.facD_ok
#print axioms LibAccFactorD.facF_ok
