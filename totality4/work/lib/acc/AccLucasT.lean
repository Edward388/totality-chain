import lib.acc.AccWalshCount5
/-
  lib/acc/AccLucasT.lean — T46 shared library, P vs NP cell 5' (round 318, wall W50a). Lucas' theorem at p = 3 for
  the binomial ch of AccWalshCount5 (general form of the C(n, 3) step in AccLucas3), by Pascal induction (no polynomials): C(3q + r, 3m + j) ≡ C(q, m) · C(r, j)
  (mod 3) for r, j < 3 (luc). Hence C(n, 3^t) ≡ ⌊n / 3^t⌋ (mod 3) (luc_pow), and if C(n, 3^t) ≡ 0 (mod 3) for all
  t < k then 3^k divides n (digits_zero).
    pw3, dvT, cong2, Q, ch0_succ, luc_base, pas, md3_three, luc_01, luc_12, luc_20, luc_q, luc, ch_one, luc_three,
    luc_pow, digits_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLucasT
open LibMod
open LibAccWalshCount5 (ch ch_zero)

def pw3 : Nat → Nat
  | 0 => 1
  | t + 1 => 3 * pw3 t

/-- ⌊n / 3^t⌋. -/
def dvT : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => dvT t (dv 3 n)

theorem cong2 (a b a' b' : Nat) (ha : md 3 a = md 3 a') (hb : md 3 b = md 3 b') : md 3 (a + b) = md 3 (a' + b') := by
  rw [md_add (by decide : 0 < 3) a b, ha, hb, ← md_add (by decide : 0 < 3) a' b']

def Q (q r : Nat) : Prop := ∀ m j, j < 3 → md 3 (ch (3 * q + r) (3 * m + j)) = md 3 (ch q m * ch r j)

theorem ch0_succ (k : Nat) : ch 0 (k + 1) = 0 := rfl

theorem luc_base : Q 0 0 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rfl
  | 0, 1, _ => rfl
  | 0, 2, _ => rfl
  | m + 1, j, _ =>
    rw [show 3 * 0 + 0 = 0 from rfl, show 3 * (m + 1) + j = (3 * m + 2 + j) + 1 by lib_nat, ch0_succ, ch0_succ, Nat.zero_mul]
  | _, k + 3, h => exact absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem pas (n k : Nat) : ch (n + 1) (k + 1) = ch n k + ch n (k + 1) := rfl

theorem md3_three (x : Nat) : md 3 (x + 2 * x) = 0 := by
  rw [show x + 2 * x = 0 + 3 * x by lib_nat, md_add_mul (by decide : 0 < 3)]; rfl

theorem luc_01 (q : Nat) (h : Q q 0) : Q q 1 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rw [Nat.mul_zero, Nat.zero_add, ch_zero, ch_zero, ch_zero]
  | m + 1, 0, _ =>
    have a := h m 2 (by decide)
    have b := h (m + 1) 0 (by decide)
    show md 3 (ch (3 * q + 0) (3 * m + 2) + ch (3 * q + 0) (3 * (m + 1) + 0)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 0 + ch q (m + 1) * 1) = md 3 (ch q (m + 1) * 1)
    rw [Nat.mul_zero, Nat.zero_add]
  | m, 1, _ =>
    have a := h m 0 (by decide)
    have b := h m 1 (by decide)
    show md 3 (ch (3 * q + 0) (3 * m + 0) + ch (3 * q + 0) (3 * m + 1)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 1 + ch q m * 0) = md 3 (ch q m * 1)
    rw [Nat.mul_zero, Nat.add_zero]
  | m, 2, _ =>
    have a := h m 1 (by decide)
    have b := h m 2 (by decide)
    show md 3 (ch (3 * q + 0) (3 * m + 1) + ch (3 * q + 0) (3 * m + 2)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 0 + ch q m * 0) = md 3 (ch q m * 0)
    rw [Nat.mul_zero]
  | _, k + 3, h' => exact absurd h' (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem luc_12 (q : Nat) (h : Q q 1) : Q q 2 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rw [Nat.mul_zero, Nat.zero_add, ch_zero, ch_zero, ch_zero]
  | m + 1, 0, _ =>
    have a := h m 2 (by decide)
    have b := h (m + 1) 0 (by decide)
    show md 3 (ch (3 * q + 1) (3 * m + 2) + ch (3 * q + 1) (3 * (m + 1) + 0)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 0 + ch q (m + 1) * 1) = md 3 (ch q (m + 1) * 1)
    rw [Nat.mul_zero, Nat.zero_add]
  | m, 1, _ =>
    have a := h m 0 (by decide)
    have b := h m 1 (by decide)
    show md 3 (ch (3 * q + 1) (3 * m + 0) + ch (3 * q + 1) (3 * m + 1)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 1 + ch q m * 1) = md 3 (ch q m * 2)
    rw [show ch q m * 1 + ch q m * 1 = ch q m * 2 by lib_nat]
  | m, 2, _ =>
    have a := h m 1 (by decide)
    have b := h m 2 (by decide)
    show md 3 (ch (3 * q + 1) (3 * m + 1) + ch (3 * q + 1) (3 * m + 2)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 1 + ch q m * 0) = md 3 (ch q m * 1)
    rw [Nat.mul_zero, Nat.add_zero]
  | _, k + 3, h' => exact absurd h' (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem luc_20 (q : Nat) (h : Q q 2) : Q (q + 1) 0 := by
  intro m j hj
  match m, j, hj with
  | 0, 0, _ => rw [Nat.mul_zero, Nat.zero_add, ch_zero, ch_zero, ch_zero]
  | m + 1, 0, _ =>
    have a := h m 2 (by decide)
    have b := h (m + 1) 0 (by decide)
    show md 3 (ch (3 * q + 2) (3 * m + 2) + ch (3 * q + 2) (3 * (m + 1) + 0)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 1 + ch q (m + 1) * 1) = md 3 ((ch q m + ch q (m + 1)) * 1)
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one]
  | m, 1, _ =>
    have a := h m 0 (by decide)
    have b := h m 1 (by decide)
    show md 3 (ch (3 * q + 2) (3 * m + 0) + ch (3 * q + 2) (3 * m + 1)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 1 + ch q m * 2) = md 3 (ch (q + 1) m * 0)
    rw [Nat.mul_one, Nat.mul_zero, Nat.mul_comm (ch q m) 2, md3_three]; rfl
  | m, 2, _ =>
    have a := h m 1 (by decide)
    have b := h m 2 (by decide)
    show md 3 (ch (3 * q + 2) (3 * m + 1) + ch (3 * q + 2) (3 * m + 2)) = _
    rw [cong2 _ _ _ _ a b]
    show md 3 (ch q m * 2 + ch q m * 1) = md 3 (ch (q + 1) m * 0)
    rw [Nat.mul_one, Nat.mul_zero, Nat.add_comm, Nat.mul_comm (ch q m) 2, md3_three]; rfl
  | _, k + 3, h' => exact absurd h' (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem luc_q : ∀ q, Q q 0 ∧ Q q 1 ∧ Q q 2
  | 0 => ⟨luc_base, luc_01 0 luc_base, luc_12 0 (luc_01 0 luc_base)⟩
  | q + 1 =>
    have h0 := luc_20 q (luc_q q).2.2
    have h1 := luc_01 (q + 1) h0
    ⟨h0, h1, luc_12 (q + 1) h1⟩

/-- **Lucas at 3: C(3q + r, 3m + j) ≡ C(q, m) · C(r, j) (mod 3).** -/
theorem luc (q r m j : Nat) (hr : r < 3) (hj : j < 3) : md 3 (ch (3 * q + r) (3 * m + j)) = md 3 (ch q m * ch r j) :=
  match r, hr with
  | 0, _ => (luc_q q).1 m j hj
  | 1, _ => (luc_q q).2.1 m j hj
  | 2, _ => (luc_q q).2.2 m j hj
  | k + 3, h => absurd h (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem ch_one : ∀ n, ch n 1 = n
  | 0 => rfl
  | n + 1 => by rw [pas, ch_zero, ch_one n, Nat.add_comm]

theorem luc_three (n M : Nat) : md 3 (ch n (3 * M)) = md 3 (ch (dv 3 n) M) := by
  have e := spec 3 n
  have hr := md_lt (by decide : 0 < 3) n
  have l := luc (dv 3 n) (md 3 n) M 0 hr (by decide)
  rw [← e, ch_zero, Nat.mul_one, Nat.add_zero] at l
  exact l

/-- **C(n, 3^t) ≡ ⌊n / 3^t⌋ (mod 3).** -/
theorem luc_pow : ∀ t n, md 3 (ch n (pw3 t)) = md 3 (dvT t n)
  | 0, n => by show md 3 (ch n 1) = md 3 n; rw [ch_one]
  | t + 1, n => by
    show md 3 (ch n (3 * pw3 t)) = md 3 (dvT t (dv 3 n))
    rw [luc_three, luc_pow t (dv 3 n)]

/-- **If C(n, 3^t) ≡ 0 (mod 3) for all t < k, then n = 3^k · c.** -/
theorem digits_zero : ∀ k n, (∀ t, t < k → md 3 (ch n (pw3 t)) = 0) → ∃ c, n = pw3 k * c
  | 0, n, _ => ⟨n, (Nat.one_mul n).symm⟩
  | k + 1, n, h => by
    have h0 : md 3 n = 0 := by have q := h 0 (Nat.succ_pos k); rw [luc_pow] at q; exact q
    have hs : ∀ t, t < k → md 3 (ch (dv 3 n) (pw3 t)) = 0 := by
      intro t ht
      have q := h (t + 1) (Nat.succ_lt_succ ht)
      rw [luc_pow] at q
      rw [luc_pow]; exact q
    match digits_zero k (dv 3 n) hs with
    | ⟨c, hc⟩ =>
      refine ⟨c, ?_⟩
      have e := spec 3 n
      rw [h0, Nat.add_zero, hc] at e
      rw [e]
      show 3 * (pw3 k * c) = 3 * pw3 k * c
      generalize pw3 k = P
      lib_nat

end LibAccLucasT

#print axioms LibAccLucasT.cong2
#print axioms LibAccLucasT.ch0_succ
#print axioms LibAccLucasT.luc_base
#print axioms LibAccLucasT.pas
#print axioms LibAccLucasT.md3_three
#print axioms LibAccLucasT.luc_01
#print axioms LibAccLucasT.luc_12
#print axioms LibAccLucasT.luc_20
#print axioms LibAccLucasT.luc_q
#print axioms LibAccLucasT.luc
#print axioms LibAccLucasT.ch_one
#print axioms LibAccLucasT.luc_three
#print axioms LibAccLucasT.luc_pow
#print axioms LibAccLucasT.digits_zero
