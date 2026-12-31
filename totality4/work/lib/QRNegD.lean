/-
  lib/QRNegD.lean — T46 shared library (G2485 step 1, for agent1 T48 (sign of the inert coefficient aZ(q²))):
  for primes d = 2h + 1 ≡ 3 (mod 4) and q = 2g + 1 ≠ d, via QRChain.qr_law_iff and Euler's criterion:
    even_or_odd    g = b + b or g = b + b + 1
    par_odd_mul    par ((a + a + 1) * g) = par g
    one_pow'       1^n = 1
    mul_pow'       (a b)^n = a^n b^n
    sq_neg_one     (q − 1)² ≡ 1 (mod q)
    neg_one_sq     g even ⇒ q − 1 is a square mod q
    negd_sq        q a square mod d ⇒ −d is a square mod q:  ∃ r, q ∣ r² + d
  Lean 4 core only, proofs by hand, no axioms.
-/
import QRChain
import lib.Semi
import lib.Burnside

namespace LibQRNegD
open FTAChain FrobChain QRChain

theorem even_or_odd : ∀ g : Nat, (∃ b, g = b + b) ∨ (∃ b, g = b + b + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | g + 1 => by
    cases even_or_odd g with
    | inl h => obtain ⟨b, hb⟩ := h; exact Or.inr ⟨b, by rw [hb]⟩
    | inr h => obtain ⟨b, hb⟩ := h; exact Or.inl ⟨b + 1, by rw [hb]; lib_nat⟩

theorem par_odd_mul (a g : Nat) : par ((a + a + 1) * g) = par g := by
  rw [show (a + a + 1) * g = a * g + a * g + g by lib_nat, par_add, par_double]; rfl

theorem one_pow' : ∀ n : Nat, (1 : Nat) ^ n = 1
  | 0 => rfl
  | n + 1 => by show 1 ^ n * 1 = 1; rw [one_pow' n]

theorem mul_pow' (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b); rw [mul_pow' a b n]; lib_nat

theorem sq_neg_one (c : Nat) : rem (c + 1 + (c + 1) + 1) ((c + 1 + (c + 1)) * (c + 1 + (c + 1))) = 1 := by
  rw [show (c + 1 + (c + 1)) * (c + 1 + (c + 1)) = (c + c + 1) * (c + 1 + (c + 1) + 1) + 1 by lib_nat]
  rw [rem_add_mul (c + 1 + (c + 1)) 1 (c + c + 1)]
  exact rem_one _ (Nat.succ_pos _)

theorem not_dv_small (m n : Nat) (h0 : 0 < n) (hlt : n < m) : ¬ Dv m n := fun ⟨c, hc⟩ => by
  cases c with
  | zero => rw [hc, Nat.zero_mul] at h0; exact Nat.lt_irrefl 0 h0
  | succ c =>
    have : m ≤ n := by rw [hc, Nat.succ_mul]; exact Nat.le_add_left m _
    exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hlt this)

/-- **−1 is a square mod q when q ≡ 1 (mod 4).** -/
theorem neg_one_sq (c b : Nat) (hb : c + 1 = b + b) (hq : Pr (c + 1 + (c + 1) + 1)) :
    ∃ z, rem (c + 1 + (c + 1) + 1) (z * z) = rem (c + 1 + (c + 1) + 1) (c + 1 + (c + 1)) := by
  have hnd := not_dv_small (c + 1 + (c + 1) + 1) (c + 1 + (c + 1)) (Nat.succ_pos _) (Nat.lt_succ_self _)
  apply (euler_iff (c + 1) _ hq hnd).1
  have e1 : (c + 1 + (c + 1)) ^ (c + 1) = ((c + 1 + (c + 1)) * (c + 1 + (c + 1))) ^ b := by
    rw [hb, sq_pow]
  have e2 : rem (c + 1 + (c + 1) + 1) ((c + 1 + (c + 1)) * (c + 1 + (c + 1))) = rem (c + 1 + (c + 1) + 1) 1 :=
    (sq_neg_one c).trans (rem_one _ (Nat.succ_pos _)).symm
  rw [e1, rem_pow_congr _ _ _ e2 b, one_pow']
  exact rem_one _ (Nat.succ_pos _)

theorem not_dv_of_pow_one (m G X : Nat) (h : rem (m + 1) (X ^ (G + 1)) = 1) (h1 : 0 < m) : ¬ Dv (m + 1) X :=
  fun hd => by
    have h0 : rem (m + 1) X = rem (m + 1) 0 := (rem_zero_of_dv m X hd).trans (rem_zero_of_dv m 0 ⟨0, (Nat.zero_mul _).symm⟩).symm
    rw [rem_pow_congr m X 0 h0 (G + 1)] at h
    have z : (0 : Nat) ^ (G + 1) = 0 := Nat.mul_zero ((0 : Nat) ^ G)
    rw [z, rem_zero_of_dv m 0 ⟨0, (Nat.zero_mul _).symm⟩] at h
    exact Nat.noConfusion h

/-- **q a square mod d ⇒ −d a square mod q** (d ≡ 3 mod 4). -/
theorem negd_sq (a c : Nat) (hd : Pr (a + a + 1 + (a + a + 1) + 1)) (hq : Pr (c + 1 + (c + 1) + 1))
    (hne : a + a + 1 ≠ c + 1)
    (hsq : ∃ x, rem (a + a + 1 + (a + a + 1) + 1) (x * x) = rem (a + a + 1 + (a + a + 1) + 1) (c + 1 + (c + 1) + 1)) :
    ∃ r, rem (c + 1 + (c + 1) + 1) (r * r) = rem (c + 1 + (c + 1) + 1) ((c + 1 + (c + 1)) * (a + a + 1 + (a + a + 1) + 1)) := by
  have key := qr_law_iff (a + a + 1) (c + 1) hd hq hne
  rw [par_odd_mul] at key
  have hm : 0 < c + 1 + (c + 1) := Nat.succ_pos _
  -- q does not divide d
  have hnd : ¬ Dv (c + 1 + (c + 1) + 1) (a + a + 1 + (a + a + 1) + 1) := fun hdv => by
    cases hd.2 _ hdv with
    | inl e => exact Nat.lt_irrefl 0 (Nat.succ.inj e ▸ hm)
    | inr e =>
      apply hne
      have e' : c + 1 + (c + 1) = a + a + 1 + (a + a + 1) := Nat.succ.inj e
      exact (LibBurnside.nat_cancel (show 0 < 2 by decide) _ _ (by
        rw [show (c + 1) * 2 = c + 1 + (c + 1) by lib_nat, show (a + a + 1) * 2 = a + a + 1 + (a + a + 1) by lib_nat, e'])).symm
  have e1 : rem (c + 1 + (c + 1) + 1) ((c + 1 + (c + 1)) * (c + 1 + (c + 1))) = rem (c + 1 + (c + 1) + 1) 1 :=
    (sq_neg_one c).trans (rem_one _ hm).symm
  cases even_or_odd (c + 1) with
  | inl hev =>
    obtain ⟨b, hb⟩ := hev
    have hp : par (c + 1) = false := by rw [hb]; exact par_double b
    obtain ⟨y, hy⟩ := ((key.2 hp).1 hsq)
    obtain ⟨z, hz⟩ := neg_one_sq c b hb hq
    refine ⟨y * z, ?_⟩
    rw [show y * z * (y * z) = y * y * (z * z) by lib_nat, rem_mul_congr2 _ _ _ _ _ hy hz]
    rw [Nat.mul_comm]
  | inr hod =>
    obtain ⟨b, hb⟩ := hod
    have hp : par (c + 1) = true := by rw [hb, par_add, par_double]; rfl
    have hnB : ¬ ∃ y, rem (c + 1 + (c + 1) + 1) (y * y) = rem (c + 1 + (c + 1) + 1) (a + a + 1 + (a + a + 1) + 1) :=
      fun hB => by
        have := key.1 ⟨fun _ => hB, fun _ => hsq⟩
        rw [hp] at this; exact Bool.noConfusion this
    have hdG : rem (c + 1 + (c + 1) + 1) ((a + a + 1 + (a + a + 1) + 1) ^ (c + 1)) = rem (c + 1 + (c + 1) + 1) (c + 1 + (c + 1)) := by
      cases euler_pm (c + 1) _ hq hnd with
      | inl h1 => exact absurd ((euler_iff (c + 1) _ hq hnd).1 h1) hnB
      | inr h2 => exact h2.trans (rem_of_lt _ _ (Nat.lt_succ_self _)).symm
    have hX : rem (c + 1 + (c + 1) + 1) (((c + 1 + (c + 1)) * (a + a + 1 + (a + a + 1) + 1)) ^ (c + 1)) = 1 := by
      rw [mul_pow', rem_mul_congr2 _ _ _ _ _ rfl hdG]
      have e2' : ∀ M : Nat, M ^ (c + 1) * M = (M * M) ^ b * (M * M) := fun M => by
        rw [hb]
        show M ^ (b + b) * M * M = _
        rw [← sq_pow]; lib_nat
      have e2 := e2' (c + 1 + (c + 1))
      rw [e2, rem_mul_congr2 _ _ _ _ _ (rem_pow_congr _ _ _ e1 b) e1, one_pow']
      exact rem_one _ hm
    exact (euler_iff (c + 1) _ hq (not_dv_of_pow_one _ c _ hX hm)).1 hX

end LibQRNegD

#print axioms LibQRNegD.par_odd_mul
#print axioms LibQRNegD.sq_neg_one
#print axioms LibQRNegD.neg_one_sq
#print axioms LibQRNegD.negd_sq

#print axioms LibQRNegD.even_or_odd
#print axioms LibQRNegD.one_pow'
#print axioms LibQRNegD.mul_pow'
#print axioms LibQRNegD.not_dv_small
#print axioms LibQRNegD.not_dv_of_pow_one
