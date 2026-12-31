/-
  lib/Valuation.lean — T46 shared library, cycle 116: the p-adic valuation v_p.

  For q > 1:
    qr q n              computes (n / q, n % q) in core and checks n = q c + r, r < q by Bool (otherwise LibMod's dv, md) — hence qr = (dv, md)
    vpF, vp q n         the number of times n can be divided by q, and the remaining quotient
    vp_spec             n > 0 ⇒ n = q^(vp n) · m, q ∤ m
    euclid              q prime, q ∣ ab ⇒ q ∣ a ∨ q ∣ b
    tests: vp 2 96 = 5, vp 3 162 = 4 (decide)
  (General version of agent2 BSD "2-adic valuation argument" and hodge/Fermat8.v2 (no specification).)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimePow
import lib.NatSub

namespace LibVal
open LibMod LibPrimePow

def qr (q n : Nat) : Nat × Nat :=
  cond (Nat.beq n (q * (n / q) + n % q)) (cond (Nat.blt (n % q) q) (n / q, n % q) (dv q n, md q n)) (dv q n, md q n)

theorem qr_spec {q : Nat} (_hq : 0 < q) (n : Nat) : (qr q n).1 = dv q n ∧ (qr q n).2 = md q n := by
  unfold qr
  cases h1 : Nat.beq n (q * (n / q) + n % q)
  · exact ⟨rfl, rfl⟩
  · cases h2 : Nat.blt (n % q) q
    · exact ⟨rfl, rfl⟩
    · have e := beq_true h1
      have lt : n % q < q := Nat.le_of_ble_eq_true h2
      have ⟨r1, r2⟩ := md_unique lt e
      exact ⟨r2.symm, r1.symm⟩

def vpF (q : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | f + 1, n =>
    cond (Nat.beq n 0) (0, n)
      (cond (Nat.beq (qr q n).2 0) ((vpF q f (qr q n).1).1 + 1, (vpF q f (qr q n).1).2) (0, n))

def vp (q n : Nat) : Nat := (vpF q n n).1
def vpRest (q n : Nat) : Nat := (vpF q n n).2

theorem pow_succ' (q e : Nat) : q ^ (e + 1) = q ^ e * q := rfl

/-- **Specification.** If fuel f ≥ n > 0, then n = q^e·m, q ∤ m. -/
theorem vpF_spec {q : Nat} (hq : 1 < q) : ∀ f n, 0 < n → n ≤ f →
    n = q ^ (vpF q f n).1 * (vpF q f n).2 ∧ ¬ q ∣ (vpF q f n).2
  | 0, n, hn, hf => absurd (Nat.lt_of_lt_of_le hn hf) (Nat.lt_irrefl 0)
  | f + 1, n, hn, hf => by
    have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq
    have ⟨e1, e2⟩ := qr_spec hq0 n
    show n = q ^ (cond (Nat.beq n 0) _ _ : Nat × Nat).1 * (cond (Nat.beq n 0) _ _ : Nat × Nat).2 ∧
      ¬ q ∣ (cond (Nat.beq n 0) _ _ : Nat × Nat).2
    cases h0 : Nat.beq n 0
    · show n = q ^ (cond (Nat.beq (qr q n).2 0) _ _ : Nat × Nat).1 * (cond (Nat.beq (qr q n).2 0) _ _ : Nat × Nat).2 ∧
        ¬ q ∣ (cond (Nat.beq (qr q n).2 0) _ _ : Nat × Nat).2
      cases hr : Nat.beq (qr q n).2 0
      · -- q ∤ n
        refine ⟨by show n = 1 * n; lib_nat, fun hd => ?_⟩
        have hd' : q ∣ n := hd
        have := md_zero_of_dvd hq0 hd'
        rw [e2, this] at hr; exact Bool.noConfusion hr
      · -- n = q · c, c < n
        have hmd : md q n = 0 := by rw [← e2]; exact beq_true hr
        have hs := spec q n
        rw [hmd, ← e1] at hs
        generalize (qr q n).1 = c at hs ⊢
        have hc : 0 < c := by
          cases c with
          | zero => rw [hs] at hn; exact absurd hn (by show ¬ 0 < q * 0 + 0; rw [show q * 0 + 0 = 0 by lib_nat]; exact Nat.lt_irrefl 0)
          | succ c => exact Nat.succ_le_succ (Nat.zero_le c)
        have hcn : c < n := by
          rw [hs]
          have : c * 1 < c * q := Nat.mul_lt_mul_of_pos_left hq hc
          rw [show c * 1 = c by lib_nat] at this
          rw [show q * c + 0 = c * q by lib_nat]; exact this
        have ⟨i1, i2⟩ := vpF_spec hq f c hc (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hcn hf))
        refine ⟨?_, i2⟩
        show n = q ^ ((vpF q f c).1 + 1) * (vpF q f c).2
        rw [pow_succ', hs]
        conv => lhs; rw [i1]
        lib_nat
    · have : n = 0 := beq_true h0
      rw [this] at hn; exact absurd hn (Nat.lt_irrefl 0)

theorem vp_spec {q n : Nat} (hq : 1 < q) (hn : 0 < n) : n = q ^ vp q n * vpRest q n ∧ ¬ q ∣ vpRest q n :=
  vpF_spec hq n n hn (Nat.le_refl n)

/-- **Euclid's lemma.** -/
theorem euclid {q a b : Nat} (hq : Prime q) (h : q ∣ a * b) : q ∣ a ∨ q ∣ b := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
  cases dvd_dec q a hq0 with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    exact LibGcd.gauss (cop_pow hq ha 1 |> fun c d d1 d2 => c d (by show d ∣ q ^ 0 * q; rw [show q ^ 0 * q = q by show 1 * q = q; lib_nat]; exact d1) d2)
      (by rw [show b * a = a * b by lib_nat]; exact h)

example : vp 2 96 = 5 := by decide
example : vp 3 162 = 4 := by decide
example : vpRest 2 96 = 3 := by decide

end LibVal

#print axioms LibVal.qr_spec
#print axioms LibVal.vp_spec
#print axioms LibVal.euclid

#print axioms LibVal.pow_succ'
#print axioms LibVal.vpF_spec
