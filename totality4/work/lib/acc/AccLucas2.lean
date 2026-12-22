import lib.acc.AccMixedExp
/-
  lib/acc/AccLucas2.lean — T46 shared library, P vs NP cell 5' (round 329, wall W56). Lucas' theorem at p = 2 for the
  binomial ch of AccWalshCount5, by Pascal induction: C(2q + r, 2m + j) ≡ C(q, m) · C(r, j) (mod 2) for r, j < 2
  (luc2). Hence C(n, 2^t) ≡ ⌊n / 2^t⌋ (mod 2) (luc2_pow), and if C(n, 2^t) is even for all t < k then 2^k divides n
  (digits2_zero). Powers of 2 are AccMixedExp.pw2.
    dvT2, cong2, Q2, ch0_succ, luc2_base, luc2_01, luc2_10, luc2_q, luc2, ch_one, luc2_two, luc2_pow, digits2_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLucas2
open LibMod
open LibAccWalshCount5 (ch ch_zero)
open LibAccMixedExp (pw2)

/-- ⌊n / 2^t⌋. -/
def dvT2 : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => dvT2 t (dv 2 n)

theorem cong2 (a b a' b' : Nat) (ha : md 2 a = md 2 a') (hb : md 2 b = md 2 b') : md 2 (a + b) = md 2 (a' + b') := by
  rw [md_add (by decide : 0 < 2) a b, ha, hb, ← md_add (by decide : 0 < 2) a' b']

def Q2 (q r : Nat) : Prop := ∀ m j, j < 2 → md 2 (ch (2 * q + r) (2 * m + j)) = md 2 (ch q m * ch r j)

theorem ch0_succ (k : Nat) : ch 0 (k + 1) = 0 := rfl

theorem pas (n k : Nat) : ch (n + 1) (k + 1) = ch n k + ch n (k + 1) := rfl

theorem luc2_base : Q2 0 0 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rfl
  | 0, 1, _ => rfl
  | m + 1, j, _ =>
    rw [show 2 * 0 + 0 = 0 from rfl, show 2 * (m + 1) + j = (2 * m + 1 + j) + 1 by lib_nat, ch0_succ, ch0_succ, Nat.zero_mul]
  | _, k + 2, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem luc2_01 (q : Nat) (h : Q2 q 0) : Q2 q 1 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rw [Nat.mul_zero, Nat.zero_add, ch_zero, ch_zero, ch_zero]
  | m + 1, 0, _ =>
    have a := h m 1 (by decide)
    have b := h (m + 1) 0 (by decide)
    show md 2 (ch (2 * q + 0) (2 * m + 1) + ch (2 * q + 0) (2 * (m + 1) + 0)) = _
    rw [cong2 _ _ _ _ a b]
    show md 2 (ch q m * 0 + ch q (m + 1) * 1) = md 2 (ch q (m + 1) * 1)
    rw [Nat.mul_zero, Nat.zero_add]
  | m, 1, _ =>
    have a := h m 0 (by decide)
    have b := h m 1 (by decide)
    show md 2 (ch (2 * q + 0) (2 * m + 0) + ch (2 * q + 0) (2 * m + 1)) = _
    rw [cong2 _ _ _ _ a b]
    show md 2 (ch q m * 1 + ch q m * 0) = md 2 (ch q m * 1)
    rw [Nat.mul_zero, Nat.add_zero]
  | _, k + 2, h' => exact absurd h' (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem luc2_10 (q : Nat) (h : Q2 q 1) : Q2 (q + 1) 0 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rw [Nat.mul_zero, Nat.zero_add, ch_zero, ch_zero, ch_zero]
  | m + 1, 0, _ =>
    have a := h m 1 (by decide)
    have b := h (m + 1) 0 (by decide)
    show md 2 (ch (2 * q + 1) (2 * m + 1) + ch (2 * q + 1) (2 * (m + 1) + 0)) = _
    rw [cong2 _ _ _ _ a b]
    show md 2 (ch q m * 1 + ch q (m + 1) * 1) = md 2 ((ch q m + ch q (m + 1)) * 1)
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one]
  | m, 1, _ =>
    have a := h m 0 (by decide)
    have b := h m 1 (by decide)
    show md 2 (ch (2 * q + 1) (2 * m + 0) + ch (2 * q + 1) (2 * m + 1)) = _
    rw [cong2 _ _ _ _ a b]
    show md 2 (ch q m * 1 + ch q m * 1) = md 2 (ch (q + 1) m * 0)
    rw [Nat.mul_one, Nat.mul_zero, show ch q m + ch q m = 0 + 2 * ch q m by lib_nat, md_add_mul (by decide : 0 < 2)]
  | _, k + 2, h' => exact absurd h' (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem luc2_q : ∀ q, Q2 q 0 ∧ Q2 q 1
  | 0 => ⟨luc2_base, luc2_01 0 luc2_base⟩
  | q + 1 =>
    have h0 := luc2_10 q (luc2_q q).2
    ⟨h0, luc2_01 (q + 1) h0⟩

/-- **Lucas at 2: C(2q + r, 2m + j) ≡ C(q, m) · C(r, j) (mod 2).** -/
theorem luc2 (q r m j : Nat) (hr : r < 2) (hj : j < 2) : md 2 (ch (2 * q + r) (2 * m + j)) = md 2 (ch q m * ch r j) :=
  match r, hr with
  | 0, _ => (luc2_q q).1 m j hj
  | 1, _ => (luc2_q q).2 m j hj
  | k + 2, h => absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem ch_one : ∀ n, ch n 1 = n
  | 0 => rfl
  | n + 1 => by rw [pas, ch_zero, ch_one n, Nat.add_comm]

theorem luc2_two (n M : Nat) : md 2 (ch n (2 * M)) = md 2 (ch (dv 2 n) M) := by
  have e := spec 2 n
  have hr := md_lt (by decide : 0 < 2) n
  have l := luc2 (dv 2 n) (md 2 n) M 0 hr (by decide)
  rw [← e, ch_zero, Nat.mul_one, Nat.add_zero] at l
  exact l

/-- **C(n, 2^t) ≡ ⌊n / 2^t⌋ (mod 2).** -/
theorem luc2_pow : ∀ t n, md 2 (ch n (pw2 t)) = md 2 (dvT2 t n)
  | 0, n => by show md 2 (ch n 1) = md 2 n; rw [ch_one]
  | t + 1, n => by
    show md 2 (ch n (2 * pw2 t)) = md 2 (dvT2 t (dv 2 n))
    rw [luc2_two, luc2_pow t (dv 2 n)]

/-- **If C(n, 2^t) is even for all t < k, then n = 2^k · c.** -/
theorem digits2_zero : ∀ k n, (∀ t, t < k → md 2 (ch n (pw2 t)) = 0) → ∃ c, n = pw2 k * c
  | 0, n, _ => ⟨n, (Nat.one_mul n).symm⟩
  | k + 1, n, h => by
    have h0 : md 2 n = 0 := by have q := h 0 (Nat.succ_pos k); rw [luc2_pow] at q; exact q
    have hs : ∀ t, t < k → md 2 (ch (dv 2 n) (pw2 t)) = 0 := by
      intro t ht
      have q := h (t + 1) (Nat.succ_lt_succ ht)
      rw [luc2_pow] at q
      rw [luc2_pow]; exact q
    match digits2_zero k (dv 2 n) hs with
    | ⟨c, hc⟩ =>
      refine ⟨c, ?_⟩
      have e := spec 2 n
      rw [h0, Nat.add_zero, hc] at e
      rw [e]
      show 2 * (pw2 k * c) = 2 * pw2 k * c
      generalize pw2 k = P
      lib_nat

end LibAccLucas2

#print axioms LibAccLucas2.cong2
#print axioms LibAccLucas2.ch0_succ
#print axioms LibAccLucas2.pas
#print axioms LibAccLucas2.luc2_base
#print axioms LibAccLucas2.luc2_01
#print axioms LibAccLucas2.luc2_10
#print axioms LibAccLucas2.luc2_q
#print axioms LibAccLucas2.luc2
#print axioms LibAccLucas2.ch_one
#print axioms LibAccLucas2.luc2_two
#print axioms LibAccLucas2.luc2_pow
#print axioms LibAccLucas2.digits2_zero
