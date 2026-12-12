/-
  bsd/CongruentFamily.lean — T39 cycle 12: the descent of E_p : y² = x³ − p²x closes for every prime
  p ≡ 3 (mod 8).

  Lean 4 core plus bsd/CongruentDescent (nonres_dv, desc_p, desc_2p) and QRChain (gauss_lemma, mu).

    mu_two          μ(h, 2) = 2j + 1 for h = 4j + 1 (Gauss's count for a = 2)
    two_nonres      2 is not a square mod p = 8j + 3
    desc_2          d = 2 : N² = 2M⁴ + 2p²e⁴ ⇒ p ∣ M and p ∣ e
    family_rank0    for every prime p = 8j + 3, every class d ∈ {2, p, 2p} of the descent on
                    E'_p : y² = x³ + 4p²x has only solutions with p ∣ M and p ∣ e (no primitive one);
                    the negative classes have no real point (BSDChain.real_insoluble), and the image of
                    E_p is {±1, ±p} (2-torsion). With the exact sequence of the 2-isogeny descent
                    (Silverman AEC X.4, cited) rank E_p(Q) = log₂(4·1/4) = 0: no prime p ≡ 3 (mod 8)
                    is a congruent number.
-/
import bsd.CongruentDescent

namespace CongruentFamily
open FTAChain FrobChain QRChain ESChain BSDChain CongruentDescent

theorem sum1_split (f : Nat → Nat) (a : Nat) : ∀ b, sum1 (a + b) f = sum1 a f + sum1 b (fun k => f (a + k))
  | 0 => rfl
  | b + 1 => by
    show sum1 (a + b) f + f (a + b + 1) = sum1 a f + (sum1 b (fun k => f (a + k)) + f (a + (b + 1)))
    rw [sum1_split f a b, nadd_assoc]; rfl

theorem sum1_zero (f : Nat → Nat) : ∀ n, (∀ k, 0 < k → k ≤ n → f k = 0) → sum1 n f = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sum1 n f + f (n + 1) = 0
    rw [sum1_zero f n (fun k hk hkn => h k hk (Nat.le_succ_of_le hkn)), h (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl _)]

theorem sum1_one (f : Nat → Nat) : ∀ n, (∀ k, 0 < k → k ≤ n → f k = 1) → sum1 n f = n
  | 0, _ => rfl
  | n + 1, h => by
    show sum1 n f + f (n + 1) = n + 1
    rw [sum1_one f n (fun k hk hkn => h k hk (Nat.le_succ_of_le hkn)), h (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl _)]

/-- Gauss's count for a = 2 and h = 4j + 1. -/
theorem mu_two (j : Nat) : mu (j + j + (j + j) + 1) 2 = j + j + 1 := by
  unfold mu
  -- k ≤ 2j: 2k ≤ 4j < h, so lk = 0;  2j < k ≤ 4j + 1: 2k > h, so lk = 1
  show sum1 ((j + j) + (j + j + 1)) (lk (j + j + (j + j + 1)) 2) = j + j + 1
  rw [sum1_split]
  have low : sum1 (j + j) (lk (j + j + (j + j + 1)) 2) = 0 := by
    apply sum1_zero
    intro k hk hkn
    unfold lk rk
    apply ite_eq_left
    rw [rem_of_lt]
    · show 2 * k ≤ j + j + (j + j + 1)
      rw [Nat.two_mul]
      exact Nat.le_trans (Nat.add_le_add hkn hkn) (Nat.le_succ _)
    · show 2 * k < j + j + (j + j + 1) + (j + j + (j + j + 1)) + 1
      rw [Nat.two_mul]
      exact Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_trans hkn (Nat.le_add_right _ _))
        (Nat.le_trans hkn (Nat.le_add_right _ _)))
  have high : sum1 (j + j + 1) (fun k => lk (j + j + (j + j + 1)) 2 (j + j + k)) = j + j + 1 := by
    apply sum1_one
    intro k hk hkn
    unfold lk rk
    apply ite_eq_right
    intro hle
    rw [rem_of_lt] at hle
    · -- 2(2j + k) ≥ 4j + 2 > h
      rw [Nat.two_mul] at hle
      have a1 : j + j + (j + j + 1) < (j + j + 1) + (j + j + 1) := by
        show (j + j + (j + j)).succ < ((j + j + 1) + (j + j)).succ
        exact Nat.succ_lt_succ (Nat.add_lt_add_right (Nat.lt_succ_self (j + j)) (j + j))
      have a2 : (j + j + 1) + (j + j + 1) ≤ (j + j + k) + (j + j + k) :=
        Nat.add_le_add (Nat.add_le_add_left hk (j + j)) (Nat.add_le_add_left hk (j + j))
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a1 a2) hle)
    · show 2 * (j + j + k) < j + j + (j + j + 1) + (j + j + (j + j + 1)) + 1
      rw [Nat.two_mul]
      apply Nat.lt_succ_of_le
      apply Nat.add_le_add <;> exact Nat.add_le_add_left hkn _
  rw [low, high, Nat.zero_add]

theorem par_odd (j : Nat) : par (j + j + 1) = true := by
  show (!par (j + j)) = true
  rw [par_double]; rfl

/-- 2 is not a square mod p = 8j + 3. -/
theorem two_nonres (j : Nat) (hp : Pr ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) :
    ¬ ∃ x, rem ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) (x * x)
        = rem ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) 2 := by
  intro hx
  have hnd : ¬ Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) 2 :=
    not_dv_two (j + j) hp
  have g := (gauss_lemma (j + j + (j + j) + 1) 2 hp hnd).mp hx
  rw [mu_two, par_odd] at g
  exact Bool.noConfusion g

/-- **d = 2**: N² = 2M⁴ + 2p²e⁴ forces p ∣ M and p ∣ e (p = 8j + 3). -/
theorem desc_2 (j : Nat) (hp : Pr ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) (N M e : Nat)
    (eq : N * N = 2 * q4 M + 2 * (((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) *
      ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) * q4 e) :
    Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) M ∧
      Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) e := by
  let h := j + j + (j + j) + 1
  let P := h + h + 1
  have hP : 0 < P := Nat.zero_lt_succ _
  have hPP : 0 < P * P := Nat.mul_le_mul hP hP
  have dvPP : ∀ x, Dv P (x * (P * P)) := fun x => ⟨x * P, by rw [nmul_assoc]⟩
  -- mod p: N² ≡ 2 (M²)²
  have r1 : rem P (N * N) = rem P (2 * (M * M * (M * M))) := by
    rw [eq]
    apply rem_add_dv
    exact dv_mul_right _ _ (q4 e) (dv_mul_left 2 _ _ ⟨P, rfl⟩)
  have hM : Dv P M := dv_sq P M hp (nonres_dv h hp 2 N (M * M) (two_nonres j hp) r1)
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
      -- c² P² = 2 b⁴ P⁴ + 2 P² e⁴  ⇒  c² = 2 b⁴ P² + 2 e⁴
      have e1 : (P * P) * (c * c) = (P * P) * (2 * (q4 b * (P * P)) + 2 * q4 e) := by
        have l : N * N = (P * P) * (c * c) := by rw [hc, mul4, nmul_comm]
        have m : q4 M = q4 b * ((P * P) * (P * P)) := by
          unfold q4; rw [hb, mul4 b P b P, mul4 (b * b) (P * P) (b * b) (P * P)]
        rw [← l, eq, m]
        generalize P * P = Q
        generalize q4 b = X
        generalize q4 e = Y
        rw [nleft_distrib Q]
        have t1 : Q * (2 * (X * Q)) = 2 * (X * (Q * Q)) := by
          rw [← nmul_assoc Q 2, nmul_comm Q 2, nmul_assoc 2, ← nmul_assoc Q X Q, nmul_comm Q X,
            nmul_assoc X]
        have t2 : Q * (2 * Y) = 2 * Q * Y := by rw [← nmul_assoc, nmul_comm Q 2]
        rw [t1, t2]
      have e2 := Nat.eq_of_mul_eq_mul_left hPP e1
      have r2 : rem P (c * c) = rem P (2 * ((e * e) * (e * e))) := by
        rw [e2, nadd_comm]
        apply rem_add_dv
        exact dv_mul_left _ _ _ (dvPP _)
      exact dv_sq P e hp (nonres_dv h hp 2 c (e * e) (two_nonres j hp) r2)

/-- **The family.** For every prime p = 8j + 3, the classes d = 2, p, 2p of the 2-isogeny descent on
    y² = x³ + 4p²x have no solution with p ∤ gcd(M, e). (With BSDChain.real_insoluble for d < 0 and
    the cited exact sequence: rank of y² = x³ − p²x over Q is 0.) -/
theorem family_rank0 (j : Nat) (hp : Pr ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) (N M e : Nat) :
    (N * N = 2 * q4 M + 2 * (((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) *
      ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1)) * q4 e →
      Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) M ∧ Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) e) ∧
    (N * N = ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) * (q4 M + 4 * q4 e) →
      Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) M ∧ Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) e) ∧
    (N * N = ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) * (2 * (q4 M + q4 e)) →
      Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) M ∧ Dv ((j + j + (j + j) + 1) + (j + j + (j + j) + 1) + 1) e) :=
  ⟨desc_2 j hp N M e, desc_p (j + j) hp N M e, desc_2p (j + j) hp N M e⟩

end CongruentFamily

#print axioms CongruentFamily.sum1_split
#print axioms CongruentFamily.sum1_zero
#print axioms CongruentFamily.sum1_one
#print axioms CongruentFamily.mu_two
#print axioms CongruentFamily.par_odd
#print axioms CongruentFamily.two_nonres
#print axioms CongruentFamily.desc_2
#print axioms CongruentFamily.family_rank0
