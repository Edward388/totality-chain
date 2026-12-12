/-
  bsd/CongruentDescent.lean — T39 cycle 9: local insolubility in the 2-isogeny descent of the
  congruent-number curves E_p : y² = x³ − p²x, for every prime p ≡ 3 (mod 4) (and, with (2|p) = −1,
  p ≡ 3 (mod 8)).

  Lean 4 core plus QRChain (rem, Euler, Fermat), BSDChain (q4). Hand proofs.

  E'_p : y² = x³ + 4p²x. The classes d of the descent on E'_p are the divisors of 4p² mod squares;
  d is in the image iff N² = d M⁴ + (4p²/d) e⁴ has a solution with gcd(M, e) = 1.
    nonres_dv     if d is not a square mod p and N² ≡ d M² (mod p), then p ∣ M
    neg1_nonres   p = 2h + 1 with h odd (p ≡ 3 mod 4): −1 is not a square mod p
    desc_p        d = p :  N² = p M⁴ + 4p e⁴   ⇒ p ∣ M and p ∣ e      (p ≡ 3 mod 4)
    desc_2p       d = 2p:  N² = 2p M⁴ + 2p e⁴  ⇒ p ∣ M and p ∣ e      (p ≡ 3 mod 4)
  (d = 2 needs (2|p) = −1, i.e. p ≡ 3 mod 8: next cycle; d < 0: no real point, BSDChain.real_insoluble.)
-/
import BSDChain

namespace CongruentDescent
open FTAChain FrobChain QRChain ESChain BSDChain

theorem mul4 (a x b y : Nat) : a * x * (b * y) = a * b * (x * y) := by
  rw [nmul_assoc, ← nmul_assoc x b y, nmul_comm x b, nmul_assoc b x y, ← nmul_assoc a b]

/-- **Non-residues force divisibility.** -/
theorem nonres_dv (h : Nat) (hp : Pr (h + h + 1)) (d N M : Nat)
    (hd : ¬ ∃ x, rem (h + h + 1) (x * x) = rem (h + h + 1) d)
    (e : rem (h + h + 1) (N * N) = rem (h + h + 1) (d * (M * M))) : Dv (h + h + 1) M := by
  cases dv_dec (h + h) M with
  | inl hM => exact hM
  | inr hM =>
    exfalso
    apply hd
    cases h with
    | zero => exact absurd (h_pos 0 hp) (Nat.lt_irrefl 0)
    | succ g =>
      -- x = N · M^(2g+1); x² ≡ d M² (M^(2g+1))² = d (M^(2g+2))² ≡ d
      refine ⟨N * M ^ (g + g + 1), ?_⟩
      have hf : rem (g + 1 + (g + 1) + 1) (M ^ (g + 1 + (g + 1))) = 1 := fermat1 (g + 1) M hp hM
      have pw : M ^ (g + 1 + (g + 1)) = M ^ (g + g + 1) * M := by
        rw [Nat.succ_add]; rfl
      calc rem (g + 1 + (g + 1) + 1) (N * M ^ (g + g + 1) * (N * M ^ (g + g + 1)))
          = rem (g + 1 + (g + 1) + 1) (N * N * (M ^ (g + g + 1) * M ^ (g + g + 1))) := by rw [mul4]
        _ = rem (g + 1 + (g + 1) + 1) (d * (M * M) * (M ^ (g + g + 1) * M ^ (g + g + 1))) :=
            rem_mul_congr _ _ _ _ e
        _ = rem (g + 1 + (g + 1) + 1) (d * (M ^ (g + 1 + (g + 1)) * M ^ (g + 1 + (g + 1)))) := by
            rw [nmul_assoc, pw, mul4 (M ^ (g + g + 1)) M (M ^ (g + g + 1)) M, nmul_comm (M * M)]
        _ = rem (g + 1 + (g + 1) + 1) (d * (1 * 1)) :=
            rem_mul_congr' _ _ _ d (rem_mul_congr2 _ _ _ _ _ (hf.trans (rem_one _ (hh_pos _ hp)).symm)
              (hf.trans (rem_one _ (hh_pos _ hp)).symm))
        _ = rem (g + 1 + (g + 1) + 1) d := by rw [Nat.one_mul, Nat.mul_one]

/-- −1 (as p − 1 = 2h) is not a square mod p when h is odd. -/
theorem neg1_nonres (n : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1)) :
    ¬ ∃ x, rem ((n + n + 1) + (n + n + 1) + 1) (x * x) = rem ((n + n + 1) + (n + n + 1) + 1) ((n + n + 1) + (n + n + 1)) := by
  intro hx
  cases hx with
  | intro x hx =>
    have hnd : ¬ Dv ((n + n + 1) + (n + n + 1) + 1) ((n + n + 1) + (n + n + 1)) :=
      fun hd => not_dv_of_lt _ _ (hh_pos _ hp) (Nat.lt_succ_self _) hd
    have e1 := euler_of_sq (n + n + 1) _ x hp hnd hx
    rw [neg_pow_odd (n + n + 1) n hp] at e1
    -- 2h = 1 with h ≥ 1: impossible
    exact par_one_ne (n + n + 1) e1

theorem dv_sq (P x : Nat) (hp : Pr P) (h : Dv P (x * x)) : Dv P x :=
  match euclid P x x hp h with
  | Or.inl a => a
  | Or.inr a => a

theorem dv_q4 (P x : Nat) (hp : Pr P) (h : Dv P (q4 x)) : Dv P x :=
  dv_sq P x hp (dv_sq P _ hp h)

theorem not_dv_two (n : Nat) (_hp : Pr ((n + n + 1) + (n + n + 1) + 1)) :
    ¬ Dv ((n + n + 1) + (n + n + 1) + 1) 2 :=
  fun hd => not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
    (Nat.lt_succ_of_le (Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le (n + n)))
      (Nat.succ_le_succ (Nat.zero_le (n + n))))) hd

/-- From P ∣ N and N² = P·Y: P·(c·c) = Y with N = c P. -/
theorem cancel_square (P N Y : Nat) (hP : 0 < P) (hN : Dv P N) (e : N * N = P * Y) :
    ∃ c, P * (c * c) = Y := by
  cases hN with
  | intro c hc =>
    refine ⟨c, Nat.eq_of_mul_eq_mul_left hP ?_⟩
    rw [← e, hc, mul4 c P c P, ← nmul_assoc, nmul_comm (P * P)]

/-- The shared step: Y ≡ 0 with Y = A + X ⇒ A ≡ (P−1)·X. -/
theorem shift_neg (h A X : Nat) (e : rem (h + h + 1) (A + X) = 0) :
    rem (h + h + 1) A = rem (h + h + 1) ((h + h) * X) := by
  apply rem_cancel_add (h + h) _ _ X
  rw [e]
  have : (h + h) * X + X = X * (h + h + 1) := by rw [← Nat.succ_mul, nmul_comm]
  rw [this]
  exact (rem_add_mul (h + h) 0 X).symm

/-- **d = p**: N² = p M⁴ + 4p e⁴ forces p ∣ M and p ∣ e (p ≡ 3 mod 4). -/
theorem desc_p (n : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1)) (N M e : Nat)
    (eq : N * N = ((n + n + 1) + (n + n + 1) + 1) * (q4 M + 4 * q4 e)) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  let h := n + n + 1
  have hP : 0 < h + h + 1 := Nat.zero_lt_succ _
  have hN : Dv (h + h + 1) N := dv_sq _ N hp ⟨q4 M + 4 * q4 e, by rw [eq, nmul_comm]⟩
  cases cancel_square _ N _ hP hN eq with
  | intro c hc =>
    have z : rem (h + h + 1) (q4 M + 4 * q4 e) = 0 := by
      rw [← hc]; exact rem_zero_of_dv _ _ (dv_mul_right _ _ _ (dv_refl _))
    have s1 := shift_neg h (q4 M) (4 * q4 e) z
    have e4 : 4 * q4 e = (2 * (e * e)) * (2 * (e * e)) := by
      unfold q4; rw [mul4 2 (e * e) 2 (e * e)]
    rw [e4] at s1
    have hE : Dv (h + h + 1) e := by
      have d2 := nonres_dv h hp (h + h) (M * M) (2 * (e * e)) (neg1_nonres n hp) s1
      cases euclid _ 2 (e * e) hp d2 with
      | inl a => exact absurd a (not_dv_two n hp)
      | inr a => exact dv_sq _ e hp a
    refine ⟨?_, hE⟩
    apply dv_q4 _ M hp
    apply dv_of_rem_zero
    rw [s1]
    apply rem_zero_of_dv
    apply dv_mul_left
    exact dv_mul_left _ _ _ (dv_trans _ _ _ hE ⟨e * 2, by rw [← nmul_assoc, nmul_comm 2 e]⟩)

/-- **d = 2p**: N² = 2p M⁴ + 2p e⁴ forces p ∣ M and p ∣ e (p ≡ 3 mod 4). -/
theorem desc_2p (n : Nat) (hp : Pr ((n + n + 1) + (n + n + 1) + 1)) (N M e : Nat)
    (eq : N * N = ((n + n + 1) + (n + n + 1) + 1) * (2 * (q4 M + q4 e))) :
    Dv ((n + n + 1) + (n + n + 1) + 1) M ∧ Dv ((n + n + 1) + (n + n + 1) + 1) e := by
  let h := n + n + 1
  have hP : 0 < h + h + 1 := Nat.zero_lt_succ _
  have hN : Dv (h + h + 1) N := dv_sq _ N hp ⟨2 * (q4 M + q4 e), by rw [eq, nmul_comm]⟩
  cases cancel_square _ N _ hP hN eq with
  | intro c hc =>
    have d2 : Dv (h + h + 1) (2 * (q4 M + q4 e)) := ⟨c * c, by rw [← hc, nmul_comm]⟩
    have dS : Dv (h + h + 1) (q4 M + q4 e) :=
      match euclid _ 2 _ hp d2 with
      | Or.inl a => absurd a (not_dv_two n hp)
      | Or.inr a => a
    have s1 := shift_neg h (q4 M) (q4 e) (rem_zero_of_dv _ _ dS)
    have hE : Dv (h + h + 1) e := by
      have d3 := nonres_dv h hp (h + h) (M * M) (e * e) (neg1_nonres n hp) s1
      exact dv_sq _ e hp d3
    refine ⟨?_, hE⟩
    apply dv_q4 _ M hp
    apply dv_of_rem_zero
    rw [s1]
    apply rem_zero_of_dv
    apply dv_mul_left
    unfold q4
    exact dv_mul_left _ _ _ (dv_mul_left _ _ _ hE)

end CongruentDescent

#print axioms CongruentDescent.mul4
#print axioms CongruentDescent.nonres_dv
#print axioms CongruentDescent.neg1_nonres
#print axioms CongruentDescent.dv_sq
#print axioms CongruentDescent.dv_q4
#print axioms CongruentDescent.not_dv_two
#print axioms CongruentDescent.cancel_square
#print axioms CongruentDescent.shift_neg
#print axioms CongruentDescent.desc_p
#print axioms CongruentDescent.desc_2p
