/-
  lib/acc/AccFactor.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C1): certificates for all
  moduli up to M. Every m ≥ 1 is a product of pairwise coprime prime powers (k+1)^e with k + 1 ≤ m, e ≤ m and at most
  m factors (fac_exists, by splitting off the q-part of the least prime factor). By induction on M there is one function
  fac with such a certificate for every 1 ≤ m ≤ M (fac_fun); the prime list psUp fac M collects their primes, every
  entry is a prime k + 1 ≤ M (allP_psUp), it has at most M·M entries (len_psUp), and CertP (psUp fac M) fac m holds for
  1 ≤ m ≤ M (certP_up), with facMaxE (fac m) ≤ M (facMaxE_le).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimePow
import lib.acc.AccSymClosedM

namespace LibAccFactor
open LibAccModM LibAccLucasB LibAccCertPos LibCRTList LibZp LibAccPrimeList LibAccToLC LibAccMixedSeeds LibPrimePow

/-- pairs (k, e) with k + 1 ≤ m and e ≤ m. -/
def PairLe (m : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | ke :: ks => ke.1 + 1 ≤ m ∧ ke.2 ≤ m ∧ PairLe m ks

/-- a certificate of m: pairwise coprime prime powers with product m. -/
def FacOK (m : Nat) (ks : List (Nat × Nat)) : Prop :=
  AllPrime ks ∧ AllPosE ks ∧ PCopL (qsOf ks) ∧ prodL (qsOf ks) = m ∧ ks.length ≤ m ∧ PairLe m ks

theorem pp_eq_pow (p : Nat) : ∀ e, pp p e = p ^ e
  | 0 => rfl
  | e + 1 => by show p * pp p e = p ^ e * p; rw [pp_eq_pow p e]; exact Nat.mul_comm _ _

theorem pairLe_mono {m m' : Nat} (h : m ≤ m') : ∀ ks, PairLe m ks → PairLe m' ks
  | [], _ => trivial
  | _ :: ks, ⟨h1, h2, h3⟩ => ⟨Nat.le_trans h1 h, Nat.le_trans h2 h, pairLe_mono h ks h3⟩

theorem allL_cop (Q r : Nat) (hQ : ∀ d, d ∣ Q → d ∣ r → d = 1) : ∀ qs, prodL qs ∣ r → AllL (cop Q) qs
  | [], _ => trivial
  | q :: qs, h => ⟨fun d h1 h2 => hQ d h1 (dvd_trans' h2 (dvd_trans' ⟨prodL qs, rfl⟩ h)),
      allL_cop Q r hQ qs (dvd_trans' ⟨q, Nat.mul_comm q (prodL qs)⟩ h)⟩

theorem le_pow_self {q : Nat} (hq : 2 ≤ q) : ∀ e, e + 1 ≤ q ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    have ih := le_pow_self hq e
    show e + 1 + 1 ≤ q ^ e * q
    have h1 : 1 ≤ q ^ e := Nat.le_trans (Nat.le_add_left 1 e) ih
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left (q ^ e) hq)
    refine Nat.le_trans (Nat.add_le_add ih h1) (Nat.le_of_eq ?_)
    generalize q ^ e = a; lib_nat

/-- **Every m ≥ 1 has a certificate.** -/
theorem fac_exists : ∀ N m, m ≤ N → 1 ≤ m → ∃ ks, FacOK m ks
  | 0, _, hN, h1 => absurd (Nat.le_trans h1 hN) (Nat.not_succ_le_zero 0)
  | N + 1, m, hN, h1 => by
    match Nat.le.dest h1 with
    | ⟨0, hm⟩ => exact ⟨[], trivial, trivial, trivial, hm, Nat.zero_le m, trivial⟩
    | ⟨j + 1, hm⟩ =>
      have h2 : 2 ≤ m := hm ▸ Nat.succ_le_succ (Nat.le_add_right 1 j)
      obtain ⟨q, hq, hqd⟩ := exists_prime_dvd m m (Nat.le_refl m) h2
      obtain ⟨e, n0, he, hn0⟩ := split_q hq m m (Nat.le_refl m) h1
      match e, he with
      | 0, he => exact absurd (show q ∣ n0 from (he.trans (Nat.one_mul n0)) ▸ hqd) hn0
      | e + 1, he =>
        match n0, he, hn0 with
        | 0, he, _ => exact absurd (Nat.le_trans h1 (Nat.le_of_eq (he.trans (Nat.mul_zero _)))) (Nat.not_succ_le_zero 0)
        | n1 + 1, he, hn0 =>
          obtain ⟨k, hk⟩ := Nat.le.dest hq.1
          have hk' : q = k + 1 + 1 := hk.symm.trans (Nat.add_comm _ k)
          subst hk'
          have hQ : 2 ≤ (k + 1 + 1) ^ (e + 1) := Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
            (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 _) e)))
          have hQm : (k + 1 + 1) ^ (e + 1) ≤ m := by
            rw [he]; exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 n1))
          have hlt : n1 + 1 < m := by
            rw [he]
            refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (n1 + 1) hQ)
            show n1 + 1 < 2 * (n1 + 1)
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_of_eq (by lib_nat : n1 + 1 + 1 = 1 + (n1 + 1)))
              (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 1 n1) (n1 + 1)) (Nat.le_of_eq (by lib_nat : n1 + 1 + (n1 + 1) = 2 * (n1 + 1)))))
          obtain ⟨ks, a1, a2, a3, a4, a5, a6⟩ :=
            fac_exists N (n1 + 1) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) (Nat.le_add_left 1 n1)
          refine ⟨(k + 1, e + 1) :: ks, ⟨hq.2, a1⟩, ⟨Nat.le_add_left 1 k, Nat.le_add_left 1 e, a2⟩, ⟨?_, a3⟩, ?_, ?_, ?_⟩
          · exact allL_cop _ (n1 + 1) (fun d h1 h2 => cop_pow hq hn0 (e + 1) d (by rw [← pp_eq_pow]; exact h1) h2)
              (qsOf ks) ⟨1, ((Nat.mul_one _).trans a4).symm⟩
          · show pp (k + 1 + 1) (e + 1) * prodL (qsOf ks) = m
            rw [a4, pp_eq_pow]; exact he.symm
          · exact Nat.le_trans (Nat.succ_le_succ a5) hlt
          · exact ⟨Nat.le_trans (le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 1) h1) hqd) (Nat.le_refl _),
              Nat.le_trans (Nat.le_trans (Nat.le_succ _) (le_pow_self (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) (e + 1))) hQm,
              pairLe_mono (Nat.le_of_lt hlt) ks a6⟩

/-- **One certificate function for all moduli up to M.** -/
theorem fac_fun : ∀ M, ∃ fac : Nat → List (Nat × Nat), ∀ m, 1 ≤ m → m ≤ M → FacOK m (fac m)
  | 0 => ⟨fun _ => [], fun _ h1 h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)⟩
  | M + 1 => by
    obtain ⟨fac, hf⟩ := fac_fun M
    obtain ⟨ks, hks⟩ := fac_exists (M + 1) (M + 1) (Nat.le_refl _) (Nat.le_add_left 1 M)
    refine ⟨fun m => match Nat.beq m (M + 1) with | true => ks | false => fac m, fun m h1 h2 => ?_⟩
    show FacOK m (match Nat.beq m (M + 1) with | true => ks | false => fac m)
    cases hb : Nat.beq m (M + 1) with
    | true => have e := eq_of_beq m (M + 1) hb; subst e; exact hks
    | false =>
      match Nat.le.dest h2 with
      | ⟨0, h⟩ =>
        have e : m = M + 1 := h
        subst e; rw [beq_self] at hb; exact Bool.noConfusion hb
      | ⟨j + 1, h⟩ => exact hf m h1 (Nat.le.intro (Nat.succ.inj h))

/-- the primes of the certificates of 1, …, M. -/
def psUp (fac : Nat → List (Nat × Nat)) : Nat → List Nat
  | 0 => []
  | M + 1 => facPs (fac (M + 1)) ++ psUp fac M

/-- every entry satisfies P. -/
def AllN (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => P a ∧ AllN P l

theorem allN_app (P : Nat → Prop) : ∀ a b : List Nat, AllN P a → AllN P b → AllN P (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ⟨h1, h2⟩, hb => ⟨h1, allN_app P a b h2 hb⟩

theorem allN_nthD (P : Nat → Prop) : ∀ l : List Nat, AllN P l → ∀ i, i < l.length → P (nthD l i)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, ⟨h1, _⟩, 0, _ => h1
  | _ :: l, ⟨_, h2⟩, i + 1, h => allN_nthD P l h2 i (Nat.lt_of_succ_lt_succ h)

theorem allN_facPs (P : Nat → Prop) (m : Nat) (hP : ∀ k, k + 1 ≤ m → Prime1 k → 1 ≤ k → P k) :
    ∀ ks, AllPrime ks → AllPosE ks → PairLe m ks → AllN P (facPs ks)
  | [], _, _, _ => trivial
  | _ :: ks, ⟨p1, p2⟩, ⟨q1, _, q3⟩, ⟨r1, _, r3⟩ => ⟨hP _ r1 p1 q1, allN_facPs P m hP ks p2 q3 r3⟩

theorem len_app' : ∀ a b : List Nat, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app' a b]; lib_nat

theorem len_facPs' : ∀ ks : List (Nat × Nat), (facPs ks).length = ks.length
  | [] => rfl
  | _ :: ks => congrArg (· + 1) (len_facPs' ks)

theorem memB_app_l (x : Nat) : ∀ a b : List Nat, memB x a = true → memB x (a ++ b) = true
  | [], _, h => nomatch h
  | y :: a, b, h => by
    show (Nat.beq x y || memB x (a ++ b)) = true
    have h' : (Nat.beq x y || memB x a) = true := h
    cases hb : Nat.beq x y with
    | true => rfl
    | false => rw [hb] at h'; exact memB_app_l x a b h'

theorem memB_app_r (x : Nat) : ∀ a b : List Nat, memB x b = true → memB x (a ++ b) = true
  | [], _, h => h
  | y :: a, b, h => by
    show (Nat.beq x y || memB x (a ++ b)) = true
    rw [memB_app_r x a b h]; cases Nat.beq x y <;> rfl

theorem memB_cons_self (x : Nat) (l : List Nat) : memB x (x :: l) = true := by
  show (Nat.beq x x || memB x l) = true
  rw [beq_self]; rfl

theorem subB_self : ∀ (xs S : List Nat), (∀ x, memB x xs = true → memB x S = true) → SubB S xs
  | [], _, _ => trivial
  | x :: xs, S, h => ⟨h x (memB_cons_self x xs), subB_self xs S (fun y hy => h y (by
      show (Nat.beq y x || memB y xs) = true
      rw [hy]; cases Nat.beq y x <;> rfl))⟩

theorem facMaxE_pair (m : Nat) : ∀ ks, PairLe m ks → facMaxE ks ≤ m
  | [], _ => Nat.zero_le m
  | _ :: ks, ⟨_, h2, h3⟩ => LibAccMixedSize.maxN_le h2 (facMaxE_pair m ks h3)

section
variable (fac : Nat → List (Nat × Nat)) (M : Nat) (hf : ∀ m, 1 ≤ m → m ≤ M → FacOK m (fac m))
include hf

theorem allP_psUp : ∀ N, N ≤ M → AllN (fun k => (1 ≤ k ∧ Prime1 k) ∧ k ≤ M) (psUp fac N)
  | 0, _ => trivial
  | N + 1, hN => by
    obtain ⟨a1, a2, _, _, _, a6⟩ := hf (N + 1) (Nat.le_add_left 1 N) hN
    exact allN_app _ _ _ (allN_facPs _ (N + 1) (fun k hk p1 q1 => ⟨⟨q1, p1⟩, Nat.le_trans (Nat.le_succ k) (Nat.le_trans hk hN)⟩)
      (fac (N + 1)) a1 a2 a6) (allP_psUp N (Nat.le_trans (Nat.le_succ N) hN))

theorem len_psUp : ∀ N, N ≤ M → (psUp fac N).length ≤ N * M
  | 0, _ => Nat.zero_le _
  | N + 1, hN => by
    obtain ⟨_, _, _, _, a5, _⟩ := hf (N + 1) (Nat.le_add_left 1 N) hN
    show (facPs (fac (N + 1)) ++ psUp fac N).length ≤ (N + 1) * M
    rw [len_app', len_facPs']
    refine Nat.le_trans (Nat.add_le_add (Nat.le_trans a5 hN) (len_psUp N (Nat.le_trans (Nat.le_succ N) hN))) (Nat.le_of_eq ?_)
    lib_nat

omit hf in
theorem mem_psUp (m : Nat) (hm1 : 1 ≤ m) : ∀ N, m ≤ N → ∀ x, memB x (facPs (fac m)) = true → memB x (psUp fac N) = true
  | 0, h, _, _ => absurd (Nat.le_trans hm1 h) (Nat.not_succ_le_zero 0)
  | N + 1, h, x, hx => by
    show memB x (facPs (fac (N + 1)) ++ psUp fac N) = true
    match Nat.le.dest h with
    | ⟨0, e⟩ =>
      have e' : m = N + 1 := e
      subst e'; exact memB_app_l x _ _ hx
    | ⟨j + 1, e⟩ => exact memB_app_r x _ _ (mem_psUp m hm1 N (Nat.le.intro (Nat.succ.inj e)) x hx)

/-- **The certificates for every modulus 1 ≤ m ≤ M.** -/
theorem certP_up (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ M) : CertP (psUp fac M) fac m := by
  obtain ⟨a1, a2, a3, a4, _, _⟩ := hf m hm1 hm
  exact ⟨⟨subB_self _ _ (mem_psUp fac m hm1 M hm), a1, a3, a4⟩, a2⟩

theorem facMaxE_le (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ M) : facMaxE (fac m) ≤ M :=
  Nat.le_trans (facMaxE_pair m (fac m) (hf m hm1 hm).2.2.2.2.2) hm

end

end LibAccFactor

#print axioms LibAccFactor.pp_eq_pow
#print axioms LibAccFactor.pairLe_mono
#print axioms LibAccFactor.allL_cop
#print axioms LibAccFactor.le_pow_self
#print axioms LibAccFactor.fac_exists
#print axioms LibAccFactor.fac_fun
#print axioms LibAccFactor.allN_app
#print axioms LibAccFactor.allN_nthD
#print axioms LibAccFactor.allN_facPs
#print axioms LibAccFactor.allP_psUp
#print axioms LibAccFactor.len_app'
#print axioms LibAccFactor.len_facPs'
#print axioms LibAccFactor.len_psUp
#print axioms LibAccFactor.memB_app_l
#print axioms LibAccFactor.memB_app_r
#print axioms LibAccFactor.memB_cons_self
#print axioms LibAccFactor.subB_self
#print axioms LibAccFactor.mem_psUp
#print axioms LibAccFactor.certP_up
#print axioms LibAccFactor.facMaxE_pair
#print axioms LibAccFactor.facMaxE_le
