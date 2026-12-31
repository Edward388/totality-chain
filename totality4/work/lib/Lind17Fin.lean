/-
  lib/Lind17Fin.lean — T46 shared library (G2149, G2150): the Lind–Reichardt curve 2w² = u⁴ − 17v⁴ has no integer
  point with gcd(u, v) = 1 (so no rational point; it has points over every completion — an element of Sha[2]).
    QR17, qr_mul        n is a square mod 17;  squares mod 17 are closed under products
    qr_prod             every prime factor of n > 0 a square mod 17 ⇒ n a square mod 17   (induction, PrimePow.exists_prime_dvd)
    odd_of_prime        a prime q ≠ 2 is g + g + 1 with g ≥ 1
    w_qr                every prime factor of |w| is a square mod 17 (2 ≡ 6², 17 ∤ w, odd q by Lind17QR.p_res17)
    sq_mod17            w ≡ q² (mod 17) as integers (−1 ≡ 4²)
    lind                **2w² = u⁴ − 17v⁴, s u + r v = 1 ⇒ False**
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Lind17QR
import lib.PrimePow

namespace LibLind17Fin
open LibGcd LibMod LibNatMod LibNormPiA LibLocalTern LibLegTern LibLind17 LibLind17QR

def QR17 (n : Nat) : Prop := ∃ x : Nat, md 17 (x * x) = md 17 n

theorem qr_mul {a b : Nat} (ha : QR17 a) (hb : QR17 b) : QR17 (a * b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  refine ⟨x * y, ?_⟩
  rw [show x * y * (x * y) = (x * x) * (y * y) by lib_nat, md_mul (by decide), hx, hy, ← md_mul (by decide)]

theorem pos_of_mul {q n : Nat} (hn : 0 < n) (h : n = q * k) : 0 < k := by
  cases k with
  | zero => rw [h, show q * 0 = 0 by lib_nat] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ k => exact Nat.succ_pos k

theorem lt_of_mul {q n k : Nat} (hq : 2 ≤ q) (hk : 0 < k) (h : n = q * k) : k < n := by
  obtain ⟨c, hc⟩ := LibNatSub.le_ex hq
  rw [h, hc, show (2 + c) * k = k + (k + c * k) by lib_nat]
  have h1 : 0 < k + c * k := Nat.lt_of_lt_of_le hk (le_add' k _)
  have h2 := Nat.add_lt_add_left h1 k
  rw [show k + 0 = k from rfl] at h2
  exact h2

/-- **Products of squares mod 17.** -/
theorem qr_prod : ∀ N n, n ≤ N → 0 < n → (∀ q, LibPrimePow.Prime q → q ∣ n → QR17 q) → QR17 n
  | 0, n, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hq => by
    cases Nat.lt_or_ge n 2 with
    | inl h1 =>
      have : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h1) hn
      exact ⟨1, by rw [this]⟩
    | inr h2 =>
      obtain ⟨q, hqP, ⟨k, hk⟩⟩ := LibPrimePow.exists_prime_dvd n n (Nat.le_refl n) h2
      have hk0 := pos_of_mul hn hk
      have hlt := lt_of_mul hqP.1 hk0 hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)
      have hqk : QR17 k := qr_prod N k hkN hk0 (fun q' hq' hd => hq q' hq' (dvd_trans' hd ⟨q, by rw [hk]; lib_nat⟩))
      rw [hk]
      exact qr_mul (hq q hqP ⟨k, hk⟩) hqk

/-- a prime other than 2 is odd -/
theorem odd_of_prime {q : Nat} (hq : LibPrimePow.Prime q) (h2 : q ≠ 2) : ∃ g, q = g + g + 1 ∧ 1 ≤ g := by
  obtain ⟨c, r, hcr, hr⟩ := LibDivRem.rem_exists (m := 2) (by decide) q
  cases r with
  | zero =>
    have h2d : 2 ∣ q := ⟨c, by rw [hcr]; lib_nat⟩
    cases hq.2 2 h2d with
    | inl h => exact absurd h (by decide)
    | inr h => exact absurd h.symm h2
  | succ r =>
    have hr0 : r = 0 := by
      cases r with
      | zero => rfl
      | succ r => exact absurd hr (by
          intro h; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero r))
    rw [hr0] at hcr
    refine ⟨c, by rw [hcr]; lib_nat, ?_⟩
    cases c with
    | zero => rw [hcr] at hq; exact absurd hq.1 (by decide)
    | succ c => exact Nat.succ_le_succ (Nat.zero_le c)

theorem qr2 : QR17 2 := ⟨6, rfl⟩

/-- **Every prime factor of |w| is a square mod 17.** -/
theorem w_qr {u v w s r : Int} (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v))) :
    ∀ q, LibPrimePow.Prime q → q ∣ w.natAbs → QR17 q := fun q hq hd => by
  cases Nat.decEq q 2 with
  | isTrue h => rw [h]; exact qr2
  | isFalse h =>
    obtain ⟨g, hg, hg1⟩ := odd_of_prime hq h
    have hw : IDv ((g + g + 1 : Nat) : Int) w := by rw [← hg]; exact natAbs_idv hd
    have hne : 8 ≠ g := fun h8 => by
      rw [← h8] at hw
      exact w_not17 huv e hw
    rw [hg]
    exact p_res17 (g := g) (by rw [← hg]; exact hq.2) hg1 hne huv e hw

/-- **w is a square mod 17 (as an integer congruence).** -/
theorem sq_mod17 {u v w s r : Int} (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v))) :
    ∃ q k : Int, w = q * q + 17 * k := by
  have hw0 : 0 < w.natAbs := by
    cases hw : w.natAbs with
    | zero =>
      exfalso; apply w_not17 huv e
      exact ⟨0, by
        cases w with
        | ofNat n => have : n = 0 := hw; rw [this]; rfl
        | negSucc n => exact Nat.noConfusion hw⟩
    | succ n => exact Nat.succ_pos n
  obtain ⟨x, hx⟩ := qr_prod w.natAbs w.natAbs (Nat.le_refl _) hw0 (w_qr huv e)
  have hc : Cg 17 ((x * x : Nat) : Int) ((w.natAbs : Nat) : Int) := by
    have sA := spec 17 (x * x)
    have sB := spec 17 w.natAbs
    rw [hx] at sA
    refine ⟨((dv 17 (x * x) : Nat) : Int) - ((dv 17 w.natAbs : Nat) : Int), ?_⟩
    have eA : ((x * x : Nat) : Int) = (17 : Int) * ((dv 17 (x * x) : Nat) : Int) + ((md 17 w.natAbs : Nat) : Int) :=
      congrArg (fun t : Nat => (t : Int)) sA
    have eB : ((w.natAbs : Nat) : Int) = (17 : Int) * ((dv 17 w.natAbs : Nat) : Int) + ((md 17 w.natAbs : Nat) : Int) :=
      congrArg (fun t : Nat => (t : Int)) sB
    show _ = (17 : Int) * _
    rw [eA, eB]; lib_int
  obtain ⟨c, hcc⟩ := hc
  cases w with
  | ofNat n =>
    refine ⟨(x : Int), -c, ?_⟩
    have e1 : ((x * x : Nat) : Int) = (x : Int) * (x : Int) := rfl
    have e2 : ((Int.ofNat n).natAbs : Int) = Int.ofNat n := rfl
    rw [e1, e2] at hcc
    generalize Int.ofNat n = W at hcc ⊢
    change _ = (17 : Int) * c at hcc
    rw [show W = (x : Int) * (x : Int) - ((x : Int) * (x : Int) - W) by lib_int, hcc]; lib_int
  | negSucc n =>
    -- w = −|w| ≡ −x² ≡ (4x)² (mod 17)
    refine ⟨4 * (x : Int), c - (x : Int) * (x : Int), ?_⟩
    have e1 : ((x * x : Nat) : Int) = (x : Int) * (x : Int) := rfl
    have e2 : ((Int.negSucc n).natAbs : Int) = -(Int.negSucc n) := by
      show ((n + 1 : Nat) : Int) = -(Int.negSucc n)
      rw [← LibIntBox.negSucc_eq]; show (n : Int) + 1 = -(-((n : Int) + 1)); lib_int
    rw [e1, e2] at hcc
    generalize Int.negSucc n = W at hcc ⊢
    change _ = (17 : Int) * c at hcc
    rw [show W = -((x : Int) * (x : Int)) + ((x : Int) * (x : Int) - -W) by lib_int, hcc]; lib_int

/-- **The Lind–Reichardt curve has no integer point with gcd(u, v) = 1.** -/
theorem lind {u v w s r : Int} (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v))) :
    False := by
  obtain ⟨q, k, hq⟩ := sq_mod17 huv e
  exact final17 huv e hq

end LibLind17Fin

#print axioms LibLind17Fin.qr_mul
#print axioms LibLind17Fin.qr_prod
#print axioms LibLind17Fin.odd_of_prime
#print axioms LibLind17Fin.w_qr
#print axioms LibLind17Fin.sq_mod17
#print axioms LibLind17Fin.lind

#print axioms LibLind17Fin.pos_of_mul
#print axioms LibLind17Fin.lt_of_mul
#print axioms LibLind17Fin.qr2
