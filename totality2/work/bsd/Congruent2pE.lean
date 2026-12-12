/-
  bsd/Congruent2pE.lean — T39 cycle 30: the E-side classes d = ±2 of the descent for n = 2p,
  p ≡ 5 (mod 8), on E : y² = x³ − 4p²x.

  Lean 4 core plus bsd/Congruent2pP. With h = (p − 1)/2 = 2(2j + 1) and −2 represented by 2(p − 1):
    mul_pow'         (ab)ⁿ = aⁿbⁿ
    neg2_nonres5     −2 is not a square mod p = 8j + 5 ((2|p) = −1 and (−1|p) = +1, Euler)
    descE2           d = 2 :  N² + 2p²e⁴ = 2M⁴  ⇒ p ∣ M and p ∣ e
    descEm2          d = −2:  N² + 2M⁴ = 2p²e⁴  ⇒ p ∣ M and p ∣ e
-/
import bsd.Congruent2pP

namespace Congruent2pE
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent CongruentFamily Congruent2p

theorem mul_pow' (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [mul_pow' a b n, mul4]

/-- −2 ≡ 2(p − 1) is not a square mod p = 8j + 5. -/
theorem neg2_nonres5 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) :
    ¬ ∃ x, rem (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) (x * x)
        = rem (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)
            (2 * (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)))) := by
  intro hx
  let n := j + j + 1
  let h := n + n
  have n2 : ¬ Dv (h + h + 1) 2 := fun hd =>
    not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
      (Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_add_left 1 _) (Nat.le_add_left 1 _))) hd
  have nhh : ¬ Dv (h + h + 1) (h + h) := fun hd => not_dv_of_lt _ _ (hh_pos h hp) (Nat.lt_succ_self _) hd
  have hnd : ¬ Dv (h + h + 1) (2 * (h + h)) := fun hd =>
    match euclid _ 2 (h + h) hp hd with
    | Or.inl a => n2 a
    | Or.inr a => nhh a
  cases hx with
  | intro x hx =>
  have e1 := euler_of_sq h _ x hp hnd hx
  -- rem(2^h) = p − 1 (2 is a non-residue), rem((p−1)^h) = 1 (h even)
  have t2 : rem (h + h + 1) (2 ^ h) = h + h := by
    cases euler_pm h 2 hp n2 with
    | inl e => exact absurd ((euler_iff h 2 hp n2).mp e) (two_nonres5 j hp)
    | inr e => exact e
  have tm : rem (h + h + 1) ((h + h) ^ h) = 1 := neg_pow_even h n hp
  rw [mul_pow', rem_mul_congr2 (h + h) _ _ _ _ (t2.trans (rem_of_lt _ _ (Nat.lt_succ_self _)).symm)
    (tm.trans (rem_one _ (hh_pos h hp)).symm), Nat.mul_one, rem_of_lt _ _ (Nat.lt_succ_self _)] at e1
  exact par_one_ne h e1

theorem dv_PP (P x : Nat) : Dv P (x * (P * P)) := ⟨x * P, by rw [nmul_assoc]⟩

theorem q4_mulP (b P : Nat) : q4 (b * P) = q4 b * ((P * P) * (P * P)) := by
  unfold q4; rw [mul4 b P b P, mul4 (b * b) (P * P) (b * b) (P * P)]

/-- **E-side d = 2** (n = 2p, p = 8j + 5): N² + 2p²e⁴ = 2M⁴ forces p ∣ M and p ∣ e. -/
theorem descE2 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N + 2 * q4 e * ((((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) *
      (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) = 2 * q4 M) :
    Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) M ∧
      Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) e := by
  let h := (j + j + 1) + (j + j + 1)
  let P := h + h + 1
  have hPP : 0 < P * P := Nat.mul_le_mul (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have r1 : rem P (N * N) = rem P (2 * (M * M * (M * M))) := by
    rw [← rem_add_dv (h + h) (N * N) _ (dv_PP P (2 * q4 e)), eq]; rfl
  have hM : Dv P M := dv_sq P M hp (nonres_dv h hp 2 N (M * M) (two_nonres5 j hp) r1)
  have hN : Dv P N := by
    apply dv_sq P N hp
    apply dv_of_rem_zero
    rw [r1]
    apply rem_zero_of_dv
    exact dv_mul_left _ _ _ (dv_mul_left _ _ _ (dv_mul_left _ _ _ hM))
  refine ⟨hM, ?_⟩
  cases hN with
  | intro c hc =>
    cases hM with
    | intro b hb =>
      -- P²c² + 2e⁴P² = 2b⁴P⁴  ⇒  c² + 2e⁴ = 2b⁴P²
      have e1 : (P * P) * (c * c + 2 * q4 e) = (P * P) * (2 * (q4 b * (P * P))) := by
        have l : N * N = (P * P) * (c * c) := by rw [hc, mul4, nmul_comm]
        rw [nleft_distrib, ← l, nmul_comm (P * P) (2 * q4 e), eq, hb, q4_mulP]
        generalize P * P = Q
        generalize q4 b = X
        rw [← nmul_assoc Q 2, nmul_comm Q 2, nmul_assoc 2, ← nmul_assoc Q X Q, nmul_comm Q X, nmul_assoc X]
      have e2 := Nat.eq_of_mul_eq_mul_left hPP e1
      have z : rem P (c * c + 2 * q4 e) = 0 := by
        rw [e2]; exact rem_zero_of_dv _ _ (dv_mul_left _ _ _ (dv_PP P (q4 b)))
      have s1 := shift_neg h (c * c) (2 * q4 e) z
      have e3 : (h + h) * (2 * q4 e) = (2 * (h + h)) * ((e * e) * (e * e)) := by
        unfold q4; rw [← nmul_assoc, nmul_comm (h + h) 2]
      rw [e3] at s1
      exact dv_sq P e hp (nonres_dv h hp _ c (e * e) (neg2_nonres5 j hp) s1)

/-- **E-side d = −2** (n = 2p, p = 8j + 5): N² + 2M⁴ = 2p²e⁴ forces p ∣ M and p ∣ e. -/
theorem descEm2 (j : Nat) (hp : Pr (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1)) (N M e : Nat)
    (eq : N * N + 2 * q4 M = 2 * q4 e * ((((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) *
      (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1))) :
    Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) M ∧
      Dv (((j + j + 1) + (j + j + 1)) + ((j + j + 1) + (j + j + 1)) + 1) e := by
  let h := (j + j + 1) + (j + j + 1)
  let P := h + h + 1
  have hPP : 0 < P * P := Nat.mul_le_mul (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have z0 : rem P (N * N + 2 * q4 M) = 0 := by rw [eq]; exact rem_zero_of_dv _ _ (dv_PP P _)
  have s0 := shift_neg h (N * N) (2 * q4 M) z0
  have e3 : (h + h) * (2 * q4 M) = (2 * (h + h)) * ((M * M) * (M * M)) := by
    unfold q4; rw [← nmul_assoc, nmul_comm (h + h) 2]
  rw [e3] at s0
  have hM : Dv P M := dv_sq P M hp (nonres_dv h hp _ N (M * M) (neg2_nonres5 j hp) s0)
  have hN : Dv P N := by
    apply dv_sq P N hp
    apply dv_of_rem_zero
    rw [s0]
    apply rem_zero_of_dv
    exact dv_mul_left _ _ _ (dv_mul_left _ _ _ (dv_mul_left _ _ _ hM))
  refine ⟨hM, ?_⟩
  cases hN with
  | intro c hc =>
    cases hM with
    | intro b hb =>
      have e1 : (P * P) * (c * c + 2 * (q4 b * (P * P))) = (P * P) * (2 * q4 e) := by
        have l : N * N = (P * P) * (c * c) := by rw [hc, mul4, nmul_comm]
        rw [nleft_distrib, ← l, nmul_comm (P * P) (2 * q4 e), ← eq, hb, q4_mulP]
        congr 1
        generalize P * P = Q
        generalize q4 b = X
        rw [← nmul_assoc Q 2, nmul_comm Q 2, nmul_assoc 2, ← nmul_assoc Q X Q, nmul_comm Q X, nmul_assoc X]
      have e2 := Nat.eq_of_mul_eq_mul_left hPP e1
      have r2 : rem P (c * c) = rem P (2 * ((e * e) * (e * e))) := by
        rw [← rem_add_dv (h + h) (c * c) _ (dv_mul_left _ _ _ (dv_PP P (q4 b))), e2]; rfl
      exact dv_sq P e hp (nonres_dv h hp 2 c (e * e) (two_nonres5 j hp) r2)

end Congruent2pE

#print axioms Congruent2pE.mul_pow'
#print axioms Congruent2pE.neg2_nonres5
#print axioms Congruent2pE.dv_PP
#print axioms Congruent2pE.q4_mulP
#print axioms Congruent2pE.descE2
#print axioms Congruent2pE.descEm2
