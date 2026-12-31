/-
  lib/OrdLift.lean — T46 shared library, cycle 84: order lifting (second step toward cyclicity of 𝔽_p^×).

  In a commutative monoid (multiplication of LibSemi.CSemi):
    ord_pow        IsOrd a n, n = d·k ⇒ IsOrd (a^d) k
    pow_dvd_pow    e ≤ f ⇒ q^e ∣ q^f
    pow_lt_pow     q ≥ 2, f < e ⇒ q^f < q^e
    ord_lift       IsOrd a M, IsOrd b n, n ∤ M ⇒ there is an element of order greater than M
                   (choose q^e ∣ n, q^e ∤ M; the product of b^{n/q^e} (order q^e) and a^{q^f} (order M₀, M = q^f M₀) has order q^e M₀ > M)
  So the order of an element of maximal order is a multiple of the order of every element (next cycle: primitive roots).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimePow
import lib.Burnside

namespace LibOrdLift
open LibSemi LibOrd LibPrimePow

variable {R : Type} (K : CSemi R)

theorem cancel_dvd {d k j : Nat} (hd : 0 < d) (h : d * k ∣ d * j) : k ∣ j := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, LibBurnside.nat_cancel hd _ _ (by rw [show j * d = d * j by lib_nat, hc]; lib_nat)⟩

/-- **Order of a power.** -/
theorem ord_pow {a : R} {n d k : Nat} (h : IsOrd K a n) (hn : n = d * k) (hk : 0 < k) : IsOrd K (pw K a d) k := by
  have hd : 0 < d := by
    cases d with
    | zero => rw [hn, show 0 * k = 0 by lib_nat] at h; exact absurd h.1 (Nat.lt_irrefl 0)
    | succ d => exact Nat.succ_le_succ (Nat.zero_le d)
  refine ⟨hk, ?_, ?_⟩
  · rw [← pw_mul, ← hn]; exact h.2.1
  · intro j hj hjk e
    rw [← pw_mul] at e
    have h1 := (ord_dvd K h _).1 e
    rw [hn] at h1
    have h2 := cancel_dvd hd h1
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_of_dvd' hj h2) hjk)

theorem pow_dvd_pow (q e : Nat) : ∀ f, e ≤ f → q ^ e ∣ q ^ f
  | 0, h => by
    cases e with
    | zero => exact LibGcd.dvd_refl' _
    | succ e => exact absurd h (fun h' => Nat.not_succ_le_zero e h')
  | f + 1, h => by
    cases Nat.lt_or_eq_of_le h with
    | inl hl =>
      obtain ⟨c, hc⟩ := pow_dvd_pow q e f (Nat.le_of_lt_succ hl)
      exact ⟨c * q, by show q ^ f * q = _; rw [hc]; lib_nat⟩
    | inr he => rw [he]; exact LibGcd.dvd_refl' _

theorem pow_le_pow {q : Nat} (hq : 0 < q) (f : Nat) : ∀ e, f ≤ e → q ^ f ≤ q ^ e
  | 0, h => by
    cases f with
    | zero => exact Nat.le_refl _
    | succ f => exact absurd h (fun h' => Nat.not_succ_le_zero f h')
  | e + 1, h => by
    cases Nat.lt_or_eq_of_le h with
    | inl hl =>
      have := pow_le_pow hq f e (Nat.le_of_lt_succ hl)
      show q ^ f ≤ q ^ e * q
      have h2 : q ^ e * 1 ≤ q ^ e * q := Nat.mul_le_mul_left _ hq
      rw [show q ^ e * 1 = q ^ e by lib_nat] at h2
      exact Nat.le_trans this h2
    | inr he => rw [he]; exact Nat.le_refl _

theorem pow_lt_pow {q : Nat} (hq : 2 ≤ q) {f e : Nat} (h : f < e) : q ^ f < q ^ e := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  cases e with
  | zero => exact absurd h (Nat.not_lt_zero f)
  | succ e =>
    have h1 := pow_le_pow hq0 f e (Nat.le_of_lt_succ h)
    show q ^ f < q ^ e * q
    have hp := pow_pos hq0 e
    have h2 : q ^ e * 1 < q ^ e * q := Nat.mul_lt_mul_of_pos_left hq hp
    rw [show q ^ e * 1 = q ^ e by lib_nat] at h2
    exact Nat.lt_of_le_of_lt h1 h2

/-- **Order lifting.** -/
theorem ord_lift {a b : R} {M n : Nat} (ha : IsOrd K a M) (hb : IsOrd K b n) (h : ¬ n ∣ M) :
    ∃ c L, IsOrd K c L ∧ M < L := by
  obtain ⟨q, e, hq, ⟨r, hr⟩, hqM⟩ := pp_witness M n n (Nat.le_refl n) hb.1 h
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
  obtain ⟨f, M0, hM, hM0⟩ := split_q hq M M (Nat.le_refl M) ha.1
  have hqe : 0 < q ^ e := pow_pos hq0 e
  have hM0p : 0 < M0 := by
    cases M0 with
    | zero => rw [hM, show q ^ f * 0 = 0 by lib_nat] at ha; exact absurd ha.1 (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
  have hb' : IsOrd K (pw K b r) (q ^ e) := ord_pow K hb (by rw [hr]; lib_nat) hqe
  have ha' : IsOrd K (pw K a (q ^ f)) M0 := ord_pow K ha hM hM0p
  have hfe : f < e := by
    cases Nat.lt_or_ge f e with
    | inl hl => exact hl
    | inr hg =>
      exfalso; apply hqM
      exact LibGcd.dvd_trans' (pow_dvd_pow q e f hg) ⟨M0, hM⟩
  refine ⟨K.mul (pw K b r) (pw K a (q ^ f)), q ^ e * M0, ord_mul_coprime K hb' ha' (cop_pow hq hM0 e), ?_⟩
  rw [hM]
  exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow hq.1 hfe) hM0p

end LibOrdLift

#print axioms LibOrdLift.ord_pow
#print axioms LibOrdLift.pow_lt_pow
#print axioms LibOrdLift.ord_lift

#print axioms LibOrdLift.cancel_dvd
#print axioms LibOrdLift.pow_dvd_pow
#print axioms LibOrdLift.pow_le_pow
